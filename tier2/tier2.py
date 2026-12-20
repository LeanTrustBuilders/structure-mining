#!/usr/bin/env python3
"""Tier 2: the laws of the API templates, stated for a family in its own vocabulary and checked by Lean.

  python3 -I tier2/tier2.py generate --dataset DIR --probes PROBES.json --out WORK [--top 40] [--upto]
                                     [--kinds axiom,entry] [--after RESULTS.json]
  python3 -I tier2/tier2.py run --project CHECKOUT --work WORK [--jobs 1] [--timeout 1800]
  python3 -I tier2/tier2.py merge --base WORK --update WORK2
  python3 -I tier2/tier2.py report --work WORK --probes PROBES.json --md REPORT.md
  python3 -I tier2/tier2.py sameness --work WORK --md REPORT.md [--dataset DIR]

The laws are the axioms of the API templates (`templates/StructureTemplates/*.lean`): each axiom
becomes a law, its variables named holes (`?f`) and its hypotheses premises. The API entries are
the theorems of the templates' derived blocks that use only the notations: stated where the axioms
of their block hold (`--after` the run of the axioms), they say which of them the library states. For each of the top
families of the ranking of `structure_probes.py` (those keyed by a type of the project), `generate`
points the templates' notations (`⊚`, `𝟙ₜ`, `⁻¹ₜ`, `mapₜ`, `liftₜ`, …) at the family's operations, in
one section per context (the family's own morphisms; the morphisms an action is along), and writes a
law wherever a section defines every notation the law uses. With `--upto`, the laws are those of the
template `Sameness`, with `≈ₜ` (on morphisms) or `≋ₜ` (on an action's fibres) pointing at each
sameness the family has (see `sameness_kind`), and at `CategoryTheory.Iso`.

`run` checks the files with `lake env lean` in a built checkout of the project at the dataset's
commit, one family per process (`Checker.lean` says how a law is settled). `report` sets the outcomes
against the gaps tier 0 reported: a gap is confirmed when a law using both its operations is missing,
refuted when every such law is present. `sameness` reports a `--upto` run.
"""
import argparse, collections, concurrent.futures, json, re, subprocess, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import structure_probes as sp  # noqa: E402

HERE = Path(__file__).resolve().parent
TEMPLATES = HERE.parent / "templates" / "StructureTemplates"


# --- the laws: the axioms of the templates ---------------------------------------------------------

NOTATION = re.compile(r'^local (?:notation|infixr|infixl|infix|postfix|prefix)(?::\S+)?\s+"([^"]+)"')
AXIOM = re.compile(r"^(?:@\[[^\]]*\]\s*)?axiom\s+(\S+)(.*)$")
HYP = {"=", "≈ₜ", "≋ₜ", "≤", "↔"}
# a binder named like a hypothesis (`hp : Stableₜ p`, `hS`, `h₁`) is a premise whatever its type; a bare
# `h` is often a morphism (`comp_assoc (h g f)`)
HYP_NAME = re.compile(r"^h[A-Za-z0-9₀-₉][\w₀-₉']*$")

# the role each notation stands for, in the family's own morphisms and along an action
ROLE = {"⊚": "comp", "𝟙ₜ": "id", "⁻¹ₜ": "inverse", "dualₜ": "inverse", "mapₜ": "map", "comapₜ": "comap",
        "fstₜ": "projection", "sndₜ": "projection", "liftₜ": "pairing", "inlₜ": "injection×",
        "inrₜ": "injection×", "descₜ": "copairing×", "≈ₜ": "same", "≋ₜ": "fsame"}


def uses(text, token):
    """Whether `text` uses the notation `token` (a word-like token only at the start of a word)."""
    if token[0].isalpha():
        return re.search(r"(?<!\w)" + re.escape(token), text) is not None
    return token in text


THEOREM = re.compile(r"^(?:@\[[^\]]*\]\s*)?theorem\s+(\S+)(.*)$")
LOCAL_DEF = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|abbrev|structure|class)\s+(\S+)")
VARIABLE = re.compile(r"^variable\s+(.*)$")


def until_assign(decl):
    """A declaration's header: its text up to the first `:=` outside brackets."""
    depth = 0
    for i, c in enumerate(decl):
        depth += {"(": 1, "[": 1, "{": 1, "⦃": 1, ")": -1, "]": -1, "}": -1, "⦄": -1}.get(c, 0)
        if depth == 0 and decl.startswith(":=", i):
            return decl[:i].rstrip()
    return decl


def template_laws():
    """The laws of the templates, (template, block, name, statement, kind), and the notation tokens
    the templates declare. The axioms of the axiom blocks are the laws (`kind` "axiom"); the theorems
    of the derived blocks whose statements use only the notations (not the template's own
    definitions, such as `Mono` or `prodMap`) are its API entries (`kind` "entry"): for a family
    they say which entries its library already states."""
    laws, tokens = [], set()
    for path in sorted(TEMPLATES.glob("*.lean")):
        lines = path.read_text().splitlines()
        local = {m.group(1).rsplit(".", 1)[-1] for l in lines if (m := LOCAL_DEF.match(l))}
        local_re = re.compile(r"(?<![\w.'])(?:" + "|".join(map(re.escape, sorted(local))) + r")(?![\w'])") \
            if local else None
        block, variables, i = None, "", 0
        while i < len(lines):
            line = lines[i]
            if m := NOTATION.match(line):
                tokens.add(m.group(1).strip())
            if m := VARIABLE.match(line):
                variables += m.group(1) + " "
            if line.startswith("/-! ## "):
                block = line[len("/-! ## "):].replace("-/", "").strip()
            m, kind = AXIOM.match(line), "axiom"
            if not m:
                m, kind = THEOREM.match(line), "entry"
            if m and block and block.startswith("Axioms" if kind == "axiom" else "Derived"):
                decl = m.group(2)
                i += 1
                while i < len(lines) and lines[i].startswith("    "):
                    decl += " " + lines[i].strip()
                    i += 1
                if kind == "entry":
                    decl = until_assign(variables + decl)
                    if local_re and local_re.search(decl):
                        continue
                stmt = axiom_statement(decl)
                if stmt:
                    laws.append((path.stem, block.split(": ", 1)[1], m.group(1), stmt, kind))
                continue
            i += 1
    # an entry of one template may be an axiom of another (`zero_comp`: derived in `Category`, an axiom
    # of the biproducts in `Products`): it is a law
    axioms = {name for _, _, name, _, kind in laws if kind == "axiom"}
    return [l for l in laws if l[4] == "axiom" or l[2] not in axioms], tokens


def strip_ascriptions(s):
    """`(t : Homₜ X Y)` becomes `t`: no section names `Homₜ`, and unification finds the type (what is
    left unknown, such as the second factor in `fstₜ ⊚ inlₜ = 𝟙ₜ X`, is closed over)."""
    while (i := s.find(" : Homₜ")) >= 0:
        depth, j = 0, i
        while j > 0 and not (s[j - 1] == "(" and depth == 0):
            j -= 1
            depth += {")": 1, "(": -1}.get(s[j], 0)
        depth, k = 0, i
        while k < len(s) and not (s[k] == ")" and depth == 0):
            depth += {"(": 1, ")": -1}.get(s[k], 0)
            k += 1
        if j == 0 or k == len(s) or s[j:i].startswith("fun "):  # a binder's type: left, and seen
            return s
        s = s[:j - 1] + s[j:i] + s[k + 1:]
    return s


def axiom_statement(decl):
    """An axiom's binders and type as a law: variables become named holes, hypotheses premises."""
    sp_ = sp.spans(decl)
    k, variables, hyps = 0, [], []
    while k < len(sp_) and decl[sp_[k][0]] in "({[⦃":
        tok = decl[sp_[k][0]:sp_[k][1]]
        t = sp.tokens(tok[1:-1])
        if ":" in t:
            c = t.index(":")
            ty = " ".join(t[c + 1:])
            names = t[:c]
            if HYP & set(sp.tokens(ty)) or all(HYP_NAME.match(n) for n in names):
                hyps += [ty] * len(names)
            else:
                variables += names
        k += 1
    if k >= len(sp_) or decl[sp_[k][0]:sp_[k][1]] != ":":
        return None
    concl = strip_ascriptions(decl[sp_[k][1]:].strip())
    hyps = [strip_ascriptions(h) for h in hyps]
    stmt = " → ".join([f"({h})" for h in hyps] + [f"({concl})" if hyps else concl])
    for v in sorted(variables, key=len, reverse=True):
        stmt = re.sub(r"(?<![\w'?])" + re.escape(v) + r"(?![\w'])", "?" + v, stmt)
    return stmt


# --- a family's operations, and the notations pointing at them --------------------------------------

class Op:
    """An operation: its name and its statement record (binders, conclusion)."""

    def __init__(self, name, rec):
        self.name, self.rec = name, rec
        self.binders = rec.get("binders", [])
        self.explicit = [b for b in self.binders if b.get("explicit")]
        self.concl = rec.get("conclusion", "")

    def app(self, args, named=None):
        """The operation applied to `args` (explicit binder index -> text), `_` for its other explicit
        binders, and to `named` (binder name -> text) by name."""
        parts = [args.get(k, "_") for k in range(len(self.explicit))]
        parts += [f"({n} := {v})" for n, v in (named or {}).items()]
        return "(" + " ".join([self.name] + parts) + ")"

    def homs(self):
        """Indices of the explicit binders typed by the same head as the conclusion."""
        h = sp.head_args(self.concl)[0]
        return [k for k, b in enumerate(self.explicit) if sp.head_args(b["type"])[0] == h]

    def diagrammatic(self):
        """For a composition: whether its first argument is the first map (`trans f g`)."""
        hs = self.homs()
        e1, ec = sp.endpoints(self.explicit[hs[0]]["type"]), sp.endpoints(self.concl)
        return bool(e1 and ec and e1[1] == ec[1])


def map_binders(op):
    """(element binder, morphism binder) of a `map` or `comap`, as `classify` finds them."""
    hc, ac = sp.head_args(op.concl)
    for a, A in enumerate(op.explicit):
        hA, aA = sp.head_args(A["type"])
        if hA != hc or len(aA) != len(ac):
            continue
        for fi, F in enumerate(op.explicit):
            if fi != a and sp.endpoints(F["type"]):
                return a, fi
    return None, None


def side(op, which):
    """For a projection or an injection: whether it is the first (`fst`, `inl`) or the second one."""
    e = sp.endpoints(op.concl)
    if which == "projection":
        return "fst" if sp.split_conn(e[1], "×")[0] == e[2] else "snd"
    return "inl" if sp.split_conn(e[2], "×")[0] == e[1] else "inr"


def acting_ops(ds, recs, op):
    """The composition and identity of the morphisms a `map` or `comap` acts along."""
    a, fi = map_binders(op)
    if fi is None:
        return None
    head = sp.head_args(op.explicit[fi]["type"])[0]
    if head == "→":
        return {"kind": "function"}
    if head in sp.INFIX_HOMS:
        comp, idd = sp.INFIX_HOMS[head]
    else:
        comp = next((head + s for s in (".comp", ".trans") if head + s in ds.id), None)
        idd = next((head + s for s in (".id", ".refl") if head + s in ds.id), None)
    if comp in recs and idd in recs:
        return {"kind": "hom", "comp": Op(comp, recs[comp]), "id": Op(idd, recs[idd])}
    return None


# The notations take their arguments syntactically (`𝟙ₜ X` puts `X` in the identity's application):
# a function `fun X => Hom.id X` would need the instances of a bound `X`, which do not exist.

def comp_notation(op):
    """`⊚` for a composition: `g ⊚ f` is `f` followed by `g`, whatever the argument order."""
    if op == "function":
        return 'local notation:80 g:81 " ⊚ " f:80 => (g ∘ f)'
    hs = op.homs()
    if len(hs) >= 2:
        diag = op.diagrammatic()
    elif len(op.explicit) >= 2:  # binder types the parser cannot compare: go by the name
        hs, diag = [len(op.explicit) - 2, len(op.explicit) - 1], op.name.endswith(".trans")
    else:
        return None
    first, second = ("f", "g") if diag else ("g", "f")
    return f'local notation:80 g:81 " ⊚ " f:80 => {op.app({hs[0]: first, hs[1]: second})}'


def id_notation(op):
    """`𝟙ₜ X`, the identity of the object `X`, passed by position or by name, or left to unification."""
    head = 'local notation:max "𝟙ₜ " X:max => '
    if op == "function":
        return head + "(@id X)"
    e = sp.endpoints(op.concl)
    obj = e[1] if e else None
    for k, b in enumerate(op.explicit):
        if b["name"] == obj:
            return head + op.app({k: "X"})
    if any(b["name"] == obj for b in op.binders):
        return head + op.app({}, {obj: "X"})
    return head + f"((fun _ => {op.app({})}) X)"


def pair_notation(token, op, which):
    """`liftₜ f g` or `descₜ f g`, with the arguments in the order of the components."""
    hs = op.homs()
    e = sp.endpoints(op.concl)
    if which == "lift":
        swap = sp.split_conn(e[2], "×")[0] != sp.endpoints(op.explicit[hs[0]]["type"])[2]
    else:
        swap = sp.split_conn(e[1], "×")[0] != sp.endpoints(op.explicit[hs[0]]["type"])[1]
    args = {hs[0]: "g", hs[1]: "f"} if swap else {hs[0]: "f", hs[1]: "g"}
    return f'local notation:max "{token} " f:max g:max => {op.app(args)}'


def morphism_notations(ops):
    """The notations of the family's own morphisms, for the operations it has."""
    out = {}
    if "comp" in ops:
        out["⊚"] = comp_notation(ops["comp"])
    if "id" in ops:
        out["𝟙ₜ"] = id_notation(ops["id"])
    if "inverse" in ops and ops["inverse"].homs():
        inv = ops["inverse"].app({ops["inverse"].homs()[0]: "f"})
        out["⁻¹ₜ"] = f'local notation:max f:max "⁻¹ₜ" => {inv}'
        out["dualₜ"] = f'local notation:max "dualₜ " f:max => {inv}'
    for role, token in (("fst", "fstₜ"), ("snd", "sndₜ"), ("inl", "inlₜ"), ("inr", "inrₜ")):
        if role in ops:
            out[token] = f'local notation "{token}" => {ops[role].app({})}'
            # projections and injections are found by `×` in their types: the product of the objects
            out["×ₜ"] = 'local infixr:35 " ×ₜ " => _root_.Prod'
    for role, token, which in (("pairing", "liftₜ", "lift"), ("copairing×", "descₜ", "desc")):
        if role in ops:
            try:
                out[token] = pair_notation(token, ops[role], which)
            except (IndexError, TypeError):
                pass
    return {t: n for t, n in out.items() if n}


def action_notations(ops, roles, act):
    """The notations of an action: `mapₜ`, `comapₜ` (those of `roles`), and `⊚`, `𝟙ₜ` for the
    morphisms it is along."""
    out = {}
    for role, token in (("map", "mapₜ"), ("comap", "comapₜ")):
        if role in ops and role in roles:
            a, fi = map_binders(ops[role])
            if fi is not None:
                out[token] = f'local notation "{token}" => fun f a => {ops[role].app({fi: "f", a: "a"})}'
    if act:
        out["⊚"] = comp_notation("function" if act["kind"] == "function" else act["comp"])
        out["𝟙ₜ"] = id_notation("function" if act["kind"] == "function" else act["id"])
    return {t: n for t, n in out.items() if n}


def acting_head(op):
    """The head of the type of the morphisms a `map` or `comap` is along."""
    a, fi = map_binders(op)
    return None if fi is None else sp.head_args(op.explicit[fi]["type"])[0]


def action_contexts(ops, acting):
    """The sections of an action: one, or one for `map` and one for `comap` when they act along
    different morphisms (pushout along module morphisms, pullback along group morphisms), and then
    no law uses both."""
    if "map" in ops and "comap" in ops and acting_head(ops["map"]) != acting_head(ops["comap"]):
        return [("action_map", action_notations(ops, {"map"}, acting.get("map"))),
                ("action_comap", action_notations(ops, {"comap"}, acting.get("comap")))]
    return [("action", action_notations(ops, {"map", "comap"}, acting.get("map") or acting.get("comap")))]


# a Mathlib category's morphisms in a statement: the datasets record the projections `comp`, `id`
# of `CategoryStruct` (and `Functor.map`) by their structure, so both forms are looked for
CATEGORY = ("CategoryTheory.CategoryStruct", "CategoryTheory.CategoryStruct.comp",
            "CategoryTheory.CategoryStruct.id", "CategoryTheory.Functor", "CategoryTheory.Functor.map")


def bridges_of(ds, decls):
    """Theorems stating one of the family's compositions or identities (`decls`) together with the
    morphisms of a Mathlib category: the family may already sit in one (`F (g ⊚ f) = F f ≫ F g`),
    whose API then applies."""
    cat = {ds.id[c] for c in CATEGORY if c in ds.id}
    out = set()
    for d in decls:
        if d in ds.id:
            for t in ds.into("statement", ds.id[d]):
                t = int(t)
                if ds.kind[t] == "theorem" and "_private" not in ds.name[t] \
                        and cat & {int(j) for j in ds.out("statement", t)}:
                    out.add(ds.name[t])
    # the compatibility lemmas first
    return sorted(out, key=lambda n: (not n.endswith(("_comp", "_id", "_trans", "_refl")), n))


# --- sameness: what "up to isomorphism" means for a family ------------------------------------------

def sameness_kind(rec, key):
    """How a declaration could say that two members of the family `key` are the same: a `Setoid` on it,
    a `Prop`-valued relation between two of its members, or a type of them (`Nonempty (T x y)`)."""
    concl = sp.strip(rec.get("conclusion", ""))
    ex = [b for b in rec.get("binders", []) if b.get("explicit")]
    kidx = [k for k, b in enumerate(ex) if sp.head_args(b["type"])[0] == key]
    h, a = sp.head_args(concl)
    if h == "Setoid" and a and sp.head_args(a[0])[0] == key:
        return "setoid", kidx
    if len(kidx) == 2 and concl == "Prop":
        return "relation", kidx
    if len(kidx) == 2 and concl.startswith(("Type", "Sort")):
        return "type", kidx
    return None, kidx


def is_iso_type(concl):
    """Whether a conclusion is an isomorphism type: `X ≅ Y`, or a type named so (`GlobularIso …`)."""
    concl = sp.strip(concl)
    h = sp.head_args(concl)[0] or ""
    return "≅" in sp.tokens(concl) or bool(re.search(r"Iso$|Iso[A-Z]|Equivalence$", h.rsplit(".", 1)[-1]))


SAMENESS_NAME = re.compile(r"Iso|Equiv|Concord|Homotop|Cohomolog|Similar|Conjugate|Isomorphic|Congr|Setoid")


class Sameness:
    """A candidate sameness `S` of a family, and `S x y` as text."""

    def __init__(self, kind, op=None, kidx=None):
        self.kind, self.op, self.kidx = kind, op, kidx
        self.label = "Iso" if op is None else op.name.rsplit(".", 1)[-1]

    def __call__(self, x, y):
        if self.kind == "iso":
            return f"Nonempty (CategoryTheory.Iso {x} {y})"
        if self.kind == "setoid":
            return f"(@Setoid.r _ {self.op.app({})} {x} {y})"
        app = self.op.app({self.kidx[0]: x, self.kidx[1]: y})
        return app if self.kind == "relation" else f"Nonempty {app}"

    def notation(self, token):
        return f'local notation:50 x:51 " {token} " y:51 => {self("x", "y")}'


def sameness_of(ds, recs, key, candidates):
    """The family's sameness candidates, and its coherence isomorphisms (isomorphism-valued
    definitions in its namespace)."""
    same, coherence = [], []
    near = (key,) + ((sp.ns_of(key),) if sp.ns_of(key).count(".") >= 1 else ())
    for c in sorted(candidates):
        if c not in recs or "_private" in c:
            continue
        kind, kidx = sameness_kind(recs[c], key)
        # a relation or a type between two members is a sameness when it is symmetric or says so:
        # `Hom X Y` relates two members too, but it is not one
        if kind in ("relation", "type") and not (SAMENESS_NAME.search(c.rsplit(".", 1)[-1])
                                                or c + ".symm" in ds.id or c + ".refl" in ds.id):
            kind = None
        if kind:
            same.append(Sameness(kind, Op(c, recs[c]), kidx))
        elif is_iso_type(recs[c].get("conclusion", "")) and ds.kind[ds.id[c]] == "definition" \
                and sp.ns_of(c).startswith(near):
            coherence.append(c)
    return same, coherence


# --- generate --------------------------------------------------------------------------------------

# the blocks whose laws add or subtract morphisms
ADDITIVE_BLOCKS = {"preadditive", "biproducts"}
ADDITIVE = {"Add", "Zero", "AddMonoid", "AddCommMonoid", "AddGroup", "AddCommGroup", "AddZeroClass", "Module"}


def additive(ds, key):
    """Whether an instance gives the morphisms of the family `key` an addition. Without one, a law
    with `+` would elaborate with the missing instance closed over, and look open."""
    cls = {ds.id[c] for c in ADDITIVE if c in ds.id}
    for i in ds.into("statement", ds.id[key]):
        i = int(i)
        if ds.kind[i] == "instance" and cls & {int(j) for j in ds.out("statement", i)}:
            return True
    return False


def same_block(entry_block, axiom_block):
    """Whether a derived block goes with an axiom block (`functoriality` with `functoriality of
    `map``)."""
    return axiom_block.startswith(entry_block) or entry_block.startswith(axiom_block)


def laws_in(section, notations, laws, tokens, upto, skip=(), kinds=("axiom", "entry"), applies=None):
    """The laws of the kinds `kinds` every notation of which `notations` defines, outside the blocks
    `skip`: (template, name, statement, roles, kind). An API entry is stated only where the axioms of
    its block are (and, given `applies`, the names of the axioms that hold, settled in an earlier
    run, only where they all hold): the entries follow from the axioms, so `inv_comp_cancel_left` is
    not asked of a dual that is not an inverse, nor `map_mono` of fibres with no order."""
    out, seen = [], set()
    # the axiom blocks stated here, by template: an entry follows from the axioms of its own template
    # (Functor's `duality` entries need its faithful functor, not Category's duality)
    blocks = collections.defaultdict(set)
    for template, block, name, stmt, kind in laws:
        if kind == "axiom" and block not in skip and {t for t in tokens if uses(stmt, t)} <= set(notations) \
                and upto == ("≈ₜ" in stmt or "≋ₜ" in stmt):
            blocks[template, block].add(name)
    stated = {tb for tb, names in blocks.items() if applies is None or names <= applies}
    for template, block, name, stmt, kind in laws:
        if (name, stmt) in seen or block in skip or kind not in kinds:  # the category laws appear twice
            continue
        if kind == "entry" and not any(t == template and same_block(block, b) for t, b in stated):
            continue
        seen.add((name, stmt))
        used = {t for t in tokens if uses(stmt, t)}
        if upto != bool(used & {"≈ₜ", "≋ₜ"}) or not used <= set(notations):
            continue
        # an action's sections state the action's laws, not those of the morphisms it is along
        if section.startswith("action") and not used & {"mapₜ", "comapₜ", "≋ₜ"}:
            continue
        roles = sorted({("act." if section.startswith("action") and t in ("⊚", "𝟙ₜ") else "") + ROLE[t]
                        for t in used if t in ROLE})
        out.append((template, name, stmt, roles, kind))
    return out


def generate(args):
    ds = sp.Dataset(args.dataset)
    probes = json.loads(Path(args.probes).read_text())
    shapes = {f["family"]: f for f in probes["shapes"]}
    chosen = [r["family"] for r in probes["ranking"]
              if r["kind"] == "shape" and r["family"] in ds.id and ds.scope[ds.id[r["family"]]] == "project"]
    chosen = chosen[:args.top]
    if args.only:
        prev = json.loads(Path(args.only).read_text())
        keep_fams = {l["family"] for r in prev for l in r["laws"] if l.get("status") in args.status.split(",")}
        chosen = [k for k in chosen if k in keep_fams]
    laws, tokens = template_laws()
    kinds = tuple(args.kinds.split(","))
    # the axioms that hold, settled in an earlier run, by family
    holds = {}
    if args.after:
        for r in json.loads(Path(args.after).read_text()):
            holds[r["slug"]] = {l["law"] for l in r["laws"] if l.get("status") not in ("elab_error", "open", None)}
    # every operation, the compositions and identities they may act along, and the declarations that
    # may say two members of a family are the same
    names = {d for k in chosen for v in shapes[k]["roles"].values() for d in v}
    names |= {n for pair in sp.INFIX_HOMS.values() for n in pair}
    names |= {a + s for k in chosen for a in shapes[k]["acting"] for s in (".comp", ".trans", ".id", ".refl")}
    candidates = {}
    for k in chosen:
        about = {int(j) for j in ds.into("statement", ds.id[k])}
        for d in shapes[k]["roles"].values():
            about |= {int(j) for o in d if o in ds.id for j in ds.into("statement", ds.id[o])}
        candidates[k] = {ds.name[j] for j in about if ds.kind[j] in ("definition", "structure", "inductive", "instance")}
        names |= candidates[k]
    keep = lambda n: n in names
    recs = ds.facet("statement", keep=keep)
    if recs is None:
        recs = {n: r for n, r in ((n, sp.statement_from_signature(r))
                                  for n, r in ds.facet("signature", keep=keep).items()) if r}
    checker = (HERE / "Checker.lean").read_text()
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    plan = []
    for key in chosen:
        ops, acting = {}, {}
        for role, decls in shapes[key]["roles"].items():
            for d in decls:
                if d not in recs:
                    continue
                op = Op(d, recs[d])
                ops.setdefault(side(op, role) if role in ("projection", "injection×") else role, op)
                if role in ("map", "comap") and role not in acting:
                    act = acting_ops(ds, recs, op)
                    if act:
                        acting[role] = act
        same, coherence = sameness_of(ds, recs, key, candidates[key])
        # one section per context, its notations, and the laws it can state
        contexts = [("morphisms", morphism_notations(ops))] + action_contexts(ops, acting)
        skip = () if key in ds.id and additive(ds, key) else ADDITIVE_BLOCKS
        applies = holds.get(re.sub(r"[^\w]", "_", key), set()) if args.after else None
        sections = []
        for section, notations in contexts:
            if not args.upto:
                sections.append((section, notations,
                                 laws_in(section, notations, laws, tokens, False, skip, kinds, applies)))
                continue
            token = "≈ₜ" if section == "morphisms" else "≋ₜ"
            for S in same + [Sameness("iso")]:
                ns = dict(notations, **{token: S.notation(token)})
                found = [(t, f"{n}~{S.label}", s, r, k)
                         for t, n, s, r, k in laws_in(section, ns, laws, tokens, True, (), kinds)]
                sections.append((f"{section}_{S.label}", ns, found))
        sections = [s for s in sections if s[2]]
        # what the family may already have: families named inside it or around it, and theorems
        # putting it in a Mathlib category
        siblings = sorted(k for k in shapes if k != key and (k.startswith(key + ".") or key.startswith(k + ".")))
        bridges = bridges_of(ds, [d for r in ("comp", "id") for d in shapes[key]["roles"].get(r, [])])
        entry = {"family": key, "sameness": [[S.kind, S.op.name] for S in same], "coherence": coherence,
                 "siblings": [[k, sorted(shapes[k]["roles"])] for k in siblings], "bridges": bridges}
        if not sections:
            plan.append(dict(entry, slug=None, laws=[]))
            continue
        own_ops = sorted({op.name for op in ops.values() if op.name in ds.id and ds.scope[ds.id[op.name]] == "project"})
        # no unfolding up to a sameness, to stay cheap, nor for an API entry: the question there is
        # whether a lemma states it
        unfold = lambda kind: "" if args.upto or kind == "entry" else ", ".join(own_ops)
        body = ""
        for section, notations, found in sections:
            body += f"section {section}\n\n" + "\n".join(notations.values()) + "\n\n"
            body += "".join(f'#law "{key}" "{n}" [{unfold(k)}] : {s}\n' for _, n, s, _, k in found)
            body += f"\nend {section}\n\n"
        # imports: the modules of the operations and of the theorems about them, most relevant first
        used = [ds.id[op.name] for op in ops.values() if op.name in ds.id]
        used += [ds.id[a[k].name] for a in acting.values() if a["kind"] == "hom" for k in ("comp", "id")
                 if a[k].name in ds.id]
        used += [ds.id[S.op.name] for S in same if S.op.name in ds.id]
        mods = collections.Counter()
        for o in used:
            mods[ds.module[o]] += 1000
            for t in ds.into("statement", o):
                if ds.kind[int(t)] == "theorem":
                    mods[ds.module[int(t)]] += 1
        own = [m for m in dict.fromkeys(ds.module[o] for o in used) if m]
        slug = re.sub(r"[^\w]", "_", key)
        for variant, imports in (("full", [m for m, _ in mods.most_common(args.max_imports) if m]), ("min", own)):
            text = "".join(f"import {m}\n" for m in imports) + "\n" + checker + "\n" + body
            (out / f"{slug}.{variant}.lean").write_text(text)
        plan.append(dict(entry, slug=slug, roles=sorted(ops), acting=sorted(acting),
                         laws=[{"template": t, "law": n, "roles": r, "stmt": s, "kind": k}
                               for _, _, found in sections for t, n, s, r, k in found]))
    (out / "plan.json").write_text(json.dumps(plan, ensure_ascii=False, indent=1))
    print(f"{len(plan)} families, {sum(len(p['laws']) for p in plan)} laws, in {out}")


# --- run -------------------------------------------------------------------------------------------

EXHAUSTION = re.compile(r"failed to allocate|INTERNAL PANIC: out of memory|std::bad_alloc|failed to read file")


def run_one(project, work, slug, timeout):
    for variant in ("full", "min"):
        f = work / f"{slug}.{variant}.lean"
        try:
            p = subprocess.run(["lake", "env", "lean", str(f.resolve())], cwd=project, capture_output=True,
                               text=True, timeout=timeout)
            out, code = p.stdout + p.stderr, p.returncode
        except subprocess.TimeoutExpired as e:
            out, code = (e.stdout or b"").decode(errors="replace") + (e.stderr or b"").decode(errors="replace"), "timeout"
        (work / f"{slug}.{variant}.log").write_text(out)
        laws = [json.loads(l[4:]) for l in out.splitlines() if l.startswith("LAW ")]
        if laws or not EXHAUSTION.search(out):
            return {"slug": slug, "variant": variant, "exit": code, "laws": laws}
    return {"slug": slug, "variant": "min", "exit": code, "laws": []}


def run(args):
    work = Path(args.work)
    plan = json.loads((work / "plan.json").read_text())
    results = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        futs = {pool.submit(run_one, args.project, work, p["slug"], args.timeout): p for p in plan if p["slug"]}
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            results.append(r)
            print(f"{r['slug']}: {r['variant']}, exit {r['exit']}, {len(r['laws'])} laws", flush=True)
    (work / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=1))


def merge(args):
    """Put the outcomes of the run `--update` into the run `--base`: they replace the outcomes of the
    same laws, and its other laws are added (with their plan entries), such as the API entries
    of a `--kinds entry` run."""
    base, upd = Path(args.base), Path(args.update)
    results = {r["slug"]: r for r in json.loads((base / "results.json").read_text())}
    plan = {p["family"]: p for p in json.loads((base / "plan.json").read_text())}
    changed = added = 0
    for p in json.loads((upd / "plan.json").read_text()):
        if p["family"] not in plan or not plan[p["family"]]["slug"]:
            plan[p["family"]] = p
            continue
        have = {l["law"] for l in plan[p["family"]]["laws"]}
        plan[p["family"]]["laws"] += [l for l in p["laws"] if l["law"] not in have]
    for r in json.loads((upd / "results.json").read_text()):
        old = results.setdefault(r["slug"], dict(r, laws=[]))
        at = {l["law"]: k for k, l in enumerate(old["laws"])}
        for l in r["laws"]:
            if l["law"] in at:
                old["laws"][at[l["law"]]] = l
                changed += 1
            else:
                old["laws"].append(l)
                added += 1
    (base / "results.json").write_text(json.dumps(list(results.values()), ensure_ascii=False, indent=1))
    (base / "plan.json").write_text(json.dumps(list(plan.values()), ensure_ascii=False, indent=1))
    print(f"{changed} laws updated and {added} added in {base}")


# --- report ----------------------------------------------------------------------------------------

MISSING = {"derived", "rfl", "simp", "ext_simp", "simp_abel", "unfold_simp", "unfold_exact", "unfold_ext_simp",
           "open"}


def outcome(law):
    """The outcome of a law, `present` split: a lemma stating it (`present`), or a proof `exact?`
    assembled from an extensionality lemma or definitional unfolding (`derived`: no lemma states it)."""
    st = law.get("status", "no result")
    if st == "present":
        via = law.get("via", "")
        if not via or via in ("Function.comp", "rfl", "Eq.refl", "id", "congrArg", "Eq.mpr") \
                or via.endswith((".ext", "_ext", ".ext_iff", ".hext")):
            return "derived"
    return st


def report(args):
    work = Path(args.work)
    plan = {p["slug"]: p for p in json.loads((work / "plan.json").read_text()) if p["slug"]}
    results = json.loads((work / "results.json").read_text())
    probes = json.loads(Path(args.probes).read_text())
    gaps = {r["family"]: [tuple(g) for g in r["gaps"]] for r in probes["interactions"]}
    status = collections.Counter()  # (kind, outcome)
    unstated = collections.Counter()  # kind -> families with a law proved but stated by no lemma
    verdicts = collections.Counter()
    rows, gap_rows = [], []
    for r in sorted(results, key=lambda r: plan[r["slug"]]["family"]):
        fam = plan[r["slug"]]["family"]
        got = {l["law"]: l for l in r["laws"]}
        laws = plan[r["slug"]]["laws"]
        kinds_unstated = set()
        for l in laws:
            st = outcome(got.get(l["law"], {}))
            kind = l.get("kind", "axiom")
            status[kind, st] += 1
            if st in MISSING and st != "open":
                kinds_unstated.add(kind)
            rows.append([fam, l["law"], kind, st, got.get(l["law"], {}).get("via", "")])
        unstated.update(kinds_unstated)
        for pair in gaps.get(fam, []):
            # the laws using both operations of the gap
            tested = [outcome(got[l["law"]]) for l in laws if set(pair) <= set(l["roles"]) and l["law"] in got]
            tested = [s for s in tested if s and s != "elab_error"]
            if not tested:
                v = "untested"
            elif any(s in MISSING for s in tested):
                v = "confirmed"
            else:
                v = "refuted"
            verdicts[v] += 1
            gap_rows.append([fam, "–".join(pair), v, ", ".join(tested)])
    decided = verdicts["confirmed"] + verdicts["refuted"]
    meaning = {"present": "a lemma states it (`exact?` finds it)",
               "derived": "no lemma states it; `exact?` proves it from an extensionality lemma or by unfolding",
               "rfl": "no lemma states it; `rfl` proves it", "simp": "no lemma states it; `simp` proves it",
               "ext_simp": "no lemma states it; `ext <;> simp` proves it",
               "simp_abel": "no lemma states it; `simp` then `abel` proves it (after `ext` if it applies)",
               "unfold_simp": "no lemma states it; `simp` proves it once the family's operations are unfolded",
               "unfold_exact": "no lemma states it; `exact?` proves it once the family's operations are unfolded",
               "unfold_ext_simp": "no lemma states it; `ext <;> simp` proves it once the operations are unfolded",
               "open": "none of the tactics proves it: harder, or false (laws up to isomorphism)",
               "elab_error": "the statement does not elaborate: the law does not apply (no order, wrong binder)"}
    kinds = [k for k in ("axiom", "entry") if any(kk == k for kk, _ in status)]
    total = {k: sum(v for (kk, _), v in status.items() if kk == k) for k in kinds}
    proved = {k: sum(v for (kk, st), v in status.items() if kk == k and st in MISSING and st != "open")
              for k in kinds}
    head = {"axiom": "Axioms", "entry": "API entries"}
    L = ["# Tier 2 on the top families", "",
         f"{len(results)} families. The laws are the axioms of the API templates; the API entries are the",
         "theorems of their derived blocks that use only the notations (what an instance gets for free):",
         "for those, the question is whether the family's library already states them.", "",
         "| Outcome | " + " | ".join(head[k] for k in kinds) + " | Meaning |",
         "| --- |" + " --- |" * len(kinds) + " --- |"]
    outcomes = sorted({st for _, st in status}, key=lambda st: -sum(status[k, st] for k in kinds))
    L += [f"| {st} | " + " | ".join(str(status[k, st]) for k in kinds) + f" | {meaning.get(st, '')} |"
          for st in outcomes]
    L += [f"| total | " + " | ".join(str(total[k]) for k in kinds) + " | |", ""]
    L += [f"{head[k]}: {proved[k]} proved but stated by no lemma, in {unstated[k]} families." for k in kinds]
    if "entry" in kinds:
        L += ["", "An API entry is stated only where the axioms of its block hold, so for an entry every outcome but",
              "`present` means the library lacks it: `open` ones need the template's proof from the axioms."]
    L += ["", f"Tier 0 gaps: {verdicts['confirmed']} confirmed, {verdicts['refuted']} refuted, "
          f"{verdicts['untested']} not tested (no law of the templates uses both operations)"
          + (f"; precision {verdicts['confirmed'] / decided:.0%}." if decided else "."), "",
          "| Family | Gap | Verdict | Outcomes of its laws |", "| --- | --- | --- | --- |"]
    L += ["| " + " | ".join(r) + " |" for r in gap_rows]
    related = [p for p in plan.values() if p.get("siblings") or p.get("bridges")]
    if related:
        L += ["", "## What the families may already have", "",
              "Families named inside or around each family (with their roles), and theorems stating its",
              "composition or identity together with the morphisms of a Mathlib category: the family may",
              "already sit in one, whose API then applies.", "",
              "| Family | Related families | Theorems into a category |", "| --- | --- | --- |"]
        for p in sorted(related, key=lambda p: p["family"]):
            sib = "; ".join(f"`{k}` ({', '.join(r)})" for k, r in p.get("siblings", []))
            br = p.get("bridges", [])
            brs = ", ".join(f"`{b}`" for b in br[:3]) + (f" and {len(br) - 3} more" if len(br) > 3 else "")
            L.append(f"| {p['family']} | {sib} | {brs} |")
    L += ["", "| Family | Law | Kind | Outcome | Existing lemma |", "| --- | --- | --- | --- | --- |"]
    L += ["| " + " | ".join(r) + " |" for r in rows]
    Path(args.md).write_text("\n".join(L) + "\n")
    print("\n".join(L[:20]))


# the axioms of the template `Sameness` that say a sameness is a congruence, by property
CONGRUENCE = {"same_refl": "refl", "fsame_refl": "refl", "same_symm": "symm", "fsame_symm": "symm",
              "same_trans": "trans", "fsame_trans": "trans", "same_comp": "comp",
              "map_fsame": "map", "comap_fsame": "comap"}


def sameness_report(args):
    """What "up to isomorphism" can mean for each family, and how its laws fare up to it. For a setoid,
    reflexivity, symmetry and transitivity hold by construction; for a type of samenesses (`Nonempty
    (T x y)`), the table says which of `T.refl`, `T.symm`, `T.trans` the library declares, since
    `exact?` does not build the terms `Nonempty` hides."""
    work = Path(args.work)
    plan = json.loads((work / "plan.json").read_text())
    res = {r["slug"]: {l["law"]: l for l in r["laws"]} for r in json.loads((work / "results.json").read_text())}
    names = set()
    if args.dataset:
        names = {json.loads(l)["name"] for l in open(Path(args.dataset) / "decls.jsonl")}
    short = lambda n: n.replace("TauCeti.", "")
    L = ["# Laws up to a sameness", "",
         "For each family: what may say that two of its members are the same (a setoid, a `Prop`-valued",
         "relation, a type `T` with `Nonempty (T x y)`), whether it is an equivalence compatible with the",
         "family's operations, and the laws of the template `Sameness` stated up to it; then the",
         "definitions giving isomorphisms between expressions in the family's operations (coherence",
         "data). Outcomes: `present (lemma)`; `rfl`, `derived`, `simp`: proved, no lemma states it;",
         "`open`: not proved (an agent's task, or false); `n/a`: does not elaborate for this candidate.", ""]
    show = lambda g: ("n/a" if outcome(g) == "elab_error" else
                      f"present ({short(g.get('via', '')).rsplit('.', 1)[-1]})" if outcome(g) == "present"
                      else outcome(g)) if g else ""
    none = []
    props = ["refl", "symm", "trans", "comp", "map", "comap"]
    for p in plan:
        same, coh = p.get("sameness", []), p.get("coherence", [])
        if not same and not coh:
            none.append(short(p["family"]))
            continue
        got = res.get(p["slug"], {})
        by = collections.defaultdict(dict)
        ups = collections.defaultdict(list)
        for l in p["laws"]:
            ax, label = l["law"].split("~", 1)
            g = got.get(l["law"])
            if ax in CONGRUENCE:
                by[label][CONGRUENCE[ax]] = g
            elif g and outcome(g) != "elab_error":
                ups[label].append((ax, g))
        L += [f"## {short(p['family'])}", ""]
        if same:
            L += ["| Sameness | Kind | " + " | ".join(props) + " |", "|" + " --- |" * (len(props) + 2)]
            for kind, decl in same:
                label = decl.rsplit(".", 1)[-1]
                cells = []
                for pr in props:
                    g = by[label].get(pr)
                    if kind == "setoid" and pr in ("refl", "symm", "trans"):
                        cells.append("by construction")
                    elif kind == "type" and pr in ("refl", "symm", "trans"):
                        cells.append(f"`{label}.{pr}`" if f"{decl}.{pr}" in names else ("none" if names else ""))
                    else:
                        cells.append(show(g) if g else "")
                L.append(f"| `{short(decl)}` | {kind} | " + " | ".join(cells) + " |")
        for label, items in ups.items():
            L += ["", f"Up to `{label}`: " + "; ".join(f"`{ax}` {show(g)}" for ax, g in items) + "."]
        if coh:
            shown = ", ".join(f"`{short(c)}`" for c in coh[:8])
            L += ["", f"Coherence isomorphisms: {shown}" + (f" and {len(coh) - 8} more." if len(coh) > 8 else ".")]
        L.append("")
    L += ["## No sameness found", "", ", ".join(none) + "." if none else "None.", ""]
    Path(args.md).write_text("\n".join(L))
    print(f"wrote {args.md}")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    g = sub.add_parser("generate")
    g.add_argument("--dataset", required=True)
    g.add_argument("--probes", required=True)
    g.add_argument("--out", required=True)
    g.add_argument("--top", type=int, default=40)
    g.add_argument("--max-imports", type=int, default=60)
    g.add_argument("--only", help="the results.json of an earlier run: keep only the families with a law whose "
                                  "outcome is in --status")
    g.add_argument("--status", default="open")
    g.add_argument("--kinds", default="axiom,entry",
                   help="the laws to state: the templates' axioms, their API entries, or both")
    g.add_argument("--after", help="the results.json of an earlier run of the axioms: state the API entries of "
                                   "a block only where its axioms all hold")
    g.add_argument("--upto", action="store_true",
                   help="the laws of the template Sameness, up to each sameness the family has")
    r = sub.add_parser("run")
    r.add_argument("--project", required=True)
    r.add_argument("--work", required=True)
    r.add_argument("--jobs", type=int, default=1)
    r.add_argument("--timeout", type=int, default=1800)
    m = sub.add_parser("merge", help="replace outcomes in --base's results.json with those of --update")
    m.add_argument("--base", required=True)
    m.add_argument("--update", required=True)
    sm = sub.add_parser("sameness", help="report a --upto run")
    sm.add_argument("--work", required=True)
    sm.add_argument("--md", required=True)
    sm.add_argument("--dataset", help="to check which refl, symm, trans a type of samenesses has")
    rp = sub.add_parser("report")
    rp.add_argument("--work", required=True)
    rp.add_argument("--probes", required=True)
    rp.add_argument("--md", required=True)
    args = p.parse_args()
    {"generate": generate, "run": run, "merge": merge, "report": report, "sameness": sameness_report}[args.cmd](args)


if __name__ == "__main__":
    main()
