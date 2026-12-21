#!/usr/bin/env python3
"""Tier 0 preselection probes for structure mining.

Reads a trust-extract dataset (ltb-dataset/0 or /2) and lists candidate families of objects and
morphisms, the structure they seem to carry, and the gaps in their API. No Lean and no agent: minutes
on Tau Ceti. The output is a preselection for the later tiers (template tests, then agents), not
verdicts. The method is in README.md.

usage:
  python3 -I structure_probes.py --dataset DIR --out FILE.json [--md FILE.md] [--scope project|all]
                                 [--top N] [thresholds]
  python3 -I structure_probes.py --dataset DIR --sites DEFINITION
  python3 -I structure_probes.py --dataset DIR --consumers FAMILY REPORT.json
  python3 -I structure_probes.py --check CASES.json REPORT.json
  python3 -I structure_probes.py --self-test

Probes (sections of the JSON output). Those marked (statement) need the dataset's `statement`
facet (pretty-printed binder types and conclusions) and are skipped without it.
  names         structural names per namespace matched against name signatures (category, groupoid,
                map and comap, products of equivalences, monad), with the expected names absent
  shapes        (statement) definitions classified by the shape of their type: comp, id, tensor,
                swap, associator, copy, discard, projection, pairing, inverse (for × and ⊕), map
                and comap, a function as a morphism (of_function), and a monad's unit, bind and
                join; grouped into families by the head of the morphism type (of `M` for a monad)
  instances     declarations whose statement mentions an abstract class (Category, Monad,
                GaloisConnection, Nucleus, ...) and whose value uses a family's operations
  interactions  (statement) pairs of operations that the detected structure requires to interact,
                with the number of theorems whose statement mentions both; 0 is a gap
  leak          (statement) theorems whose statement mentions a family's operations and whose proof
                uses constants from the operations' own definitions that the statement does not
                mention: the API does not abstract the implementation there
  inline        proofs that unfold a definition (through `foo_def`, or definitionally for a family's
                operations) to use a lemma about what it is built from: the lemma the definition
                lacks, and the sites a refactor adding it rewrites (`--sites foo` lists them)
  consumers     (statement) for each interaction gap, the declarations whose term uses both
                operations, so handles their interaction without a law: strong when they re-derive
                it in place (the family's `ext`, or the law one level down, `dgComp_dgId` after
                unfolding `dgCompZero`), with their roadmaps (`roadmap` facet); a law with no
                consumer has no proof to serve (`--consumers FAMILY REPORT` lists the sites)
  operators     (statement) closure-like operators on sets or predicates (locally, localization,
                closure, ...) and which laws of a nucleus theorems state (monotone, inflationary,
                idempotent, preserving meets): a nucleus is a topology, whose fixed points are sheaves
  patterns      (statement) structures one definition's type shows, with the laws its lemmas' names
                state: action (`op_op`), graded predicate, functor, universal `lift`, currying,
                filter (transitivity), pairing, ternary independence relation
  gluing        (statement) restrictions along an order (`restrict x (h : V ≤ U)`, a `comap` along
                `≤`: a presheaf on a poset), and the theorems saying a property or an element is
                determined by its restrictions to the pieces of a cover (locality, gluing)
  parallel      namespaces with similar sets of declaration names, the names most neighbours have
                and a namespace lacks, and theorems with equal meaning hashes under different names
  docstrings    structural keywords in docstrings, by namespace
  ranking       families ranked by gaps, users and leak
"""
import argparse, collections, json, math, re, sys
from pathlib import Path

import numpy as np

# --- catalogue: name signatures (hints, not evidence) --------------------------------------------

NAME_SIGNATURES = {
    "category": {"ops": {"comp", "id"},
                 "laws": {"comp_assoc", "id_comp", "comp_id"}},
    "groupoid": {"ops": {"refl", "symm", "trans"},
                 "laws": {"symm_symm", "refl_trans", "trans_refl", "trans_assoc", "self_trans_symm",
                          "symm_trans_self", "refl_symm"}},
    "map and comap": {"ops": {"map", "comap"},
                      "laws": {"map_id", "map_comp", "comap_id", "comap_comp", "gc_map_comap",
                               "map_le_iff_le_comap", "map_comap_le", "le_comap_map", "map_mono",
                               "comap_mono", "map_sup", "comap_inf", "map_iSup", "comap_iInf",
                               "map_bot", "comap_top"}},
    "functorial map": {"ops": {"map"}, "laws": {"map_id", "map_comp"}},
    "products of equivalences": {"ops": {"prodCongr", "prodComm", "prodAssoc"},
                                 "laws": {"prodCongr_apply", "prodComm_apply", "prodAssoc_apply",
                                          "prodComm_symm", "prodCongr_symm", "punitProd", "prodPUnit",
                                          "sumCongr", "sumComm", "sumAssoc", "prodSumDistrib",
                                          "sumProdDistrib"}},
    "monad": {"ops": {"pure", "bind"}, "laws": {"pure_bind", "bind_pure", "bind_bind", "map_pure",
                                                 "bind_pure_comp", "join"}},
}

# --- catalogue: abstract classes whose instances count as an existing match ----------------------

CLASSES = ["CategoryTheory.Category", "CategoryTheory.CategoryStruct", "CategoryTheory.LargeCategory",
           "CategoryTheory.SmallCategory", "CategoryTheory.Groupoid", "CategoryTheory.MonoidalCategory",
           "CategoryTheory.SymmetricCategory", "CategoryTheory.CartesianMonoidalCategory",
           "CategoryTheory.CopyDiscardCategory", "CategoryTheory.MarkovCategory",
           "CategoryTheory.Preadditive", "CategoryTheory.MonoidalClosed", "CategoryTheory.Functor",
           "CategoryTheory.Adjunction", "CategoryTheory.Monad", "CategoryTheory.GrothendieckTopology",
           "Monad", "LawfulMonad", "Functor", "LawfulFunctor", "GaloisConnection", "GaloisInsertion",
           "GaloisCoinsertion", "ClosureOperator", "Nucleus", "TopCat.LocalPredicate",
           "TopCat.PrelocalPredicate"]
# kinds of declaration that count as an existing match: an instance of a class; a definition building a
# functor, an adjunction, ... (structures); any statement of a Galois connection (a Prop)
PROP_STRUCTURES = {"GaloisConnection", "GaloisInsertion", "GaloisCoinsertion"}
DATA_STRUCTURES = {"CategoryTheory.Functor", "CategoryTheory.Adjunction", "CategoryTheory.Monad",
                   "CategoryTheory.GrothendieckTopology", "ClosureOperator", "Nucleus",
                   "TopCat.LocalPredicate", "TopCat.PrelocalPredicate"}


def match_kinds(cname):
    if cname in PROP_STRUCTURES:
        return ("theorem", "definition", "instance")
    if cname in DATA_STRUCTURES:
        return ("definition", "instance")
    return ("instance",)

# --- catalogue: interactions a structure requires (role pairs) -----------------------------------

REQUIRED_PAIRS = ([("comp", "id"), ("inverse", "comp"), ("inverse", "id"), ("copy", "comp"),
                   ("discard", "comp"), ("copy", "discard"), ("copy", "swap×"), ("copy", "tensor×"),
                   ("discard", "tensor×"), ("projection", "pairing"), ("pairing", "comp"),
                   ("of_function", "comp"), ("of_function", "id"),
                   # a monad: unit laws, associativity through `join`, naturality along `map`
                   ("unit", "bind"), ("unit", "join"), ("bind", "join"), ("unit", "map"), ("join", "map"),
                   ("bind", "map")]
                  + [(r + c, s) for c in "×⊕" for r, s in (("tensor", "comp"), ("tensor", "id"))]
                  + [(r + c, "tensor" + c) for c in "×⊕" for r in ("swap", "associator", "unitor")])
MAP_PAIRS = [("map", "act.comp"), ("map", "act.id"), ("comap", "act.comp"), ("comap", "act.id"),
             ("map", "comap")]

# an order as the morphisms of a category: a proof of `V ≤ U` is the morphism. Statements print proofs
# as `⋯`, so `restrict_restrict` names no `le_trans`: its functoriality is found by lemma names
ORDER_RELS = ("≤", "⊆")

# composition and identity of the morphisms written with an infix arrow (upstream, so never classified)
INFIX_HOMS = {"→": ("Function.comp", "id"), "⟶": ("CategoryTheory.CategoryStruct.comp", "CategoryTheory.CategoryStruct.id"),
              "→ₗ[·]": ("LinearMap.comp", "LinearMap.id"), "→L[·]": ("ContinuousLinearMap.comp", "ContinuousLinearMap.id"),
              "→*": ("MonoidHom.comp", "MonoidHom.id"), "→+": ("AddMonoidHom.comp", "AddMonoidHom.id"),
              "→+*": ("RingHom.comp", "RingHom.id"), "→ₐ[·]": ("AlgHom.comp", "AlgHom.id"),
              "→ₐc[·]": ("BialgHom.comp", "BialgHom.id"), "→ₗc[·]": ("Coalgebra.Hom.comp", "Coalgebra.Hom.id"),
              "→ₜ*": ("ContinuousMonoidHom.comp", "ContinuousMonoidHom.id"),
              "≃": ("Equiv.trans", "Equiv.refl"), "≃ₗ[·]": ("LinearEquiv.trans", "LinearEquiv.refl"),
              "≃ᵐ": ("MeasurableEquiv.trans", "MeasurableEquiv.refl"), "≃ₜ": ("Homeomorph.trans", "Homeomorph.refl"),
              "≃*": ("MulEquiv.trans", "MulEquiv.refl"), "≃+*": ("RingEquiv.trans", "RingEquiv.refl"),
              "≃+": ("AddEquiv.trans", "AddEquiv.refl"), "≃ₐ[·]": ("AlgEquiv.trans", "AlgEquiv.refl"),
              "≃L[·]": ("ContinuousLinearEquiv.trans", "ContinuousLinearEquiv.refl"),
              "≃ₗᵢ[·]": ("LinearIsometryEquiv.trans", "LinearIsometryEquiv.refl"),
              "→ₗᵢ[·]": ("LinearIsometry.comp", "LinearIsometry.id"), "≃o": ("OrderIso.trans", "OrderIso.refl"),
              "→o": ("OrderHom.comp", "OrderHom.id"), "↪": ("Function.Embedding.trans", "Function.Embedding.refl"),
              "≃ₜ*": ("ContinuousMulEquiv.trans", "ContinuousMulEquiv.refl"),
              "→ₙ*": ("MulHom.comp", "MulHom.id"), "→+[·]": ("DistribMulActionHom.comp", "DistribMulActionHom.id"),
              "→*[·]": ("MulDistribMulActionHom.comp", "MulDistribMulActionHom.id"),
              "→[·]": ("MulActionHom.comp", "MulActionHom.id"),
              "→ᵃ[·]": ("AffineMap.comp", "AffineMap.id")}
# an endomorphism with object arguments only is an identity only if it is named like one: otherwise
# every `foo R M : M →ₗ[R] M` would be one
# likewise a monad's unit `α → M α`: `Set.Ici`, `nhds` and `factors` have its shape
UNIT_HINT = re.compile(r"^(pure|ret|return|dirac\w*|singleton|single|of|some|coe|const|mk|unit|η)$")
ID_HINT = re.compile(r"^(id|refl|rfl|one|identity)$|^(id|refl)[A-Z_]|_id$|Id$")
OPERATOR_HINT = re.compile(r"^(locally|localization|localize|closure|interior|hull|saturation|"
                           r"sheafif|stableInterior)", re.I)
MEET_CONSTS = ["Inter.inter", "And", "Min.min", "Lattice.inf", "SemilatticeInf.inf", "Set.inter"]
ORDER_CONSTS = ["HasSubset.Subset", "LE.le", "Set.Subset"]
DOC_KEYWORDS = re.compile(r"\b(categor(?:y|ies|ical)|functor(?:ial)?|natural (?:transformation|in)|"
                          r"adjoint|adjunction|Galois connection|monad|Kleisli|monoidal|coherence|"
                          r"sheaf|sheaves|presheaf|site|glu(?:e|ing)|locali[sz](?:e|ation|ing)|"
                          r"stable under|restriction|copy-discard|Markov categor\w*|groupoid)\b", re.I)
AUX = re.compile(r"(^_|\._|\.(match_|proof_|eq_\d|eq_def|sizeOf_spec|injEq|noConfusion|rec|recOn|"
                 r"casesOn|below|brecOn|ibelow|binductionOn|ctorIdx)(\b|_|$))")


def parse():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--dataset", help="an ltb-dataset directory made by trust-extract")
    p.add_argument("--out", help="JSON output")
    p.add_argument("--md", help="markdown summary (default: printed)")
    p.add_argument("--scope", choices=["project", "all"], default="project",
                   help="families from the project's declarations only (default) or from all")
    p.add_argument("--top", type=int, default=20, help="rows per section in the summary")
    p.add_argument("--min-ns-decls", type=int, default=6, help="parallel: least declarations per namespace")
    p.add_argument("--max-df", type=int, default=200, help="parallel: drop names in more namespaces than this")
    p.add_argument("--min-jaccard", type=float, default=0.35, help="parallel: least similarity of neighbours")
    p.add_argument("--min-shared", type=int, default=4, help="parallel: least shared names of neighbours")
    p.add_argument("--generic-degree", type=int, default=3000,
                   help="leak: constants used by more proofs than this are generic, never leaks")
    p.add_argument("--sites", metavar="DEFINITION",
                   help="list the inline uses of one definition, by the lemma they reach for, and stop")
    p.add_argument("--consumers", nargs=2, metavar=("FAMILY", "REPORT"),
                   help="list the consumer sites of one family's gaps (roles and gaps read from a report, "
                        "a JSON output on the same dataset), and stop")
    p.add_argument("--check", nargs=2, metavar=("CASES", "REPORT"),
                   help="whether the report (a JSON output) finds the known cases of a benchmark, and stop")
    p.add_argument("--self-test", action="store_true")
    return p.parse_args()


# --- dataset --------------------------------------------------------------------------------------

class Dataset:
    def __init__(self, path):
        self.path = Path(path)
        self.meta = json.loads((self.path / "meta.json").read_text())
        # streamed, with the strings shared by many rows interned: a million rows held as parsed
        # dictionaries take gigabytes
        cols = ("name", "kind", "scope", "package", "meaning", "module")
        for c in cols:
            setattr(self, c, [])
        for line in open(self.path / "decls.jsonl"):
            d = json.loads(line)
            i = d["id"]
            if i >= len(self.name):
                grow = [""] * (i + 1 - len(self.name))
                for c in cols:
                    getattr(self, c).extend(grow)
            self.name[i] = d["name"]
            self.kind[i], self.scope[i] = sys.intern(d["kind"]), sys.intern(d["scope"])
            self.package[i], self.module[i] = sys.intern(d.get("package", "")), sys.intern(d.get("module", ""))
            self.meaning[i] = d.get("hashes", {}).get("meaning", "")
        self.n = n = len(self.name)
        self.id = {nm: i for i, nm in enumerate(self.name) if nm}
        self._edges = {}
        facets = {f["name"]: f["file"] for f in self.meta.get("facets", [])}
        self.facet_files = facets

    def facet(self, name, keep=None):
        """The facet's rows by declaration, only those whose declaration `keep` accepts; streamed, so
        that a large facet (a gigabyte of signatures) is never held whole."""
        if name not in self.facet_files:
            return None
        out = {}
        for line in open(self.path / self.facet_files[name]):
            # the row starts with its declaration: skip a row before parsing it when possible
            if keep is not None:
                m = re.match(r'\{"decl":"((?:[^"\\]|\\.)*)"', line)
                if m and not keep(json.loads(f'"{m.group(1)}"')):
                    continue
            r = json.loads(line)
            if keep is None or keep(r["decl"]):
                out[r["decl"]] = r
        return out

    def edges(self, which):
        """CSR of out-edges and in-edges for `statement`, `term` or `meaning`."""
        if which not in self._edges:
            files = {e["name"]: e["file"] for e in self.meta["edges"]}
            a = np.fromfile(self.path / files[which], dtype="<i4").reshape(-1, 2)
            out = self._csr(a[:, 0], a[:, 1])
            inn = self._csr(a[:, 1], a[:, 0])
            self._edges[which] = (out, inn)
        return self._edges[which]

    def _csr(self, src, dst):
        order = np.argsort(src, kind="stable")
        s, d = src[order], dst[order]
        return np.searchsorted(s, np.arange(self.n + 1)), d

    def out(self, which, i):
        (ptr, idx), _ = self.edges(which)
        return idx[ptr[i]:ptr[i + 1]]

    def into(self, which, i):
        _, (ptr, idx) = self.edges(which)
        return idx[ptr[i]:ptr[i + 1]]

    def in_degree(self, which):
        _, (ptr, _) = self.edges(which)
        return np.diff(ptr)

    def in_scope(self, i, scope):
        return bool(self.name[i]) and (scope == "all" or self.scope[i] == "project") and not AUX.search(self.name[i])


def ns_of(name):
    return name.rsplit(".", 1)[0] if "." in name else ""


def last(name):
    return name.rsplit(".", 1)[-1]


# --- pretty-printed types -------------------------------------------------------------------------

OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"
ARROWS = re.compile(r"[→≃↪⇒⟶]")


def is_infix(tok):
    return bool(tok) and tok[0] not in "([{⟨⦃" and bool(ARROWS.search(tok))
UNIT = re.compile(r"^P?Unit(\.\{.*\})?$")


def tokens(s):
    """Top-level tokens of a pretty-printed type, brackets kept whole."""
    out, depth, cur = [], 0, ""
    for c in s:
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        if c.isspace() and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
        else:
            cur += c
    if cur:
        out.append(cur)
    return out


def strip(s):
    s = " ".join(s.split())
    while s.startswith("(") and s.endswith(")"):
        depth = 0
        for k, c in enumerate(s):
            depth += c in OPEN
            depth -= c in CLOSE
            if depth == 0 and k < len(s) - 1:
                return s
        s = s[1:-1].strip()
    return s


def spans(s):
    """(start, end) of the top-level tokens of `s`, brackets kept whole, as `tokens` cuts them."""
    out, depth, start = [], 0, None
    for k, c in enumerate(s):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        if c.isspace() and depth == 0:
            if start is not None:
                out.append((start, k))
            start = None
        elif start is None:
            start = k
    if start is not None:
        out.append((start, len(s)))
    return out


def statement_from_signature(rec):
    """A statement record (`binders`, `conclusion`, `conclusionHead`) rebuilt from a `signature` row,
    `Name.{u} (x : α) {y : β} [C α] : γ`, for datasets made without the statement facet. Roles are
    guessed from the brackets: `[…]` an instance, a binder of type `Type …` or `Sort …` a type, any
    other a variable (hypotheses included). The conclusion's head constant comes from the row's
    `refs`, when it has them."""
    text = rec.get("text", "")
    sp = spans(text)
    binders, k = [], 1  # past the name
    while k < len(sp) and text[sp[k][0]] in "({[⦃":
        tok = text[sp[k][0]:sp[k][1]]
        inner = tok[1:-1].strip()
        t = tokens(inner)
        colon = t.index(":") if ":" in t else None
        if tok[0] == "[":
            name, ty = (t[0], " ".join(t[colon + 1:])) if colon == 1 else ("", inner)
            binders.append({"name": name, "type": ty, "explicit": False, "role": "instance"})
        elif colon is not None:
            ty = " ".join(t[colon + 1:])
            role = "type" if ty.startswith(("Type", "Sort")) else "variable"
            for name in t[:colon]:
                binders.append({"name": name, "type": ty, "explicit": tok[0] == "(", "role": role})
        k += 1
    if k >= len(sp) or text[sp[k][0]:sp[k][1]] != ":" or k + 1 >= len(sp):
        return None
    c0 = sp[k + 1][0]
    concl = text[c0:]
    rec_out = {"binders": binders, "conclusion": " ".join(concl.split())}
    # the head token as printed, then the constant a reference at its position names
    t = tokens(strip(concl))
    raw = next((tok for j, tok in enumerate(t) if 0 < j < len(t) - 1 and is_infix(tok)), t[0] if t else "")
    pos = text.find(raw.lstrip("(").split(" ")[0], c0) if raw else -1
    if pos >= 0:
        hits = [r for r in rec.get("refs", []) if pos <= r[0] < pos + len(raw)]
        if hits:
            rec_out["conclusionHead"] = min(hits)[2]
    return rec_out


def head_args(s):
    """(head, args) of a type: `Kernel α (β × γ)` -> ('Kernel', ['α', 'β × γ']); infix arrows and
    equivalences give (operator, [source, target]); a plain function type gives ('→', [dom, cod])."""
    s = strip(s)
    if not s or s.startswith(("∀", "fun", "{", "[", "Type", "Sort", "Prop")):
        return None, []
    t = tokens(s)
    for k, tok in enumerate(t):
        if 0 < k < len(t) - 1 and is_infix(tok):
            op = "→" if tok == "→" else re.sub(r"\[[^\]]*\]", "[·]", tok)
            return op, [strip(" ".join(t[:k])), strip(" ".join(t[k + 1:]))]
    if t[0][0] in OPEN:  # `(F.obj X) …` names no family
        return None, []
    return t[0], [strip(a) for a in t[1:]]


def split_conn(s, conn):
    """`a × b` -> (a, b) for the connective `×` or `⊕`, splitting at the first top-level one."""
    t = tokens(strip(s))
    if conn in t:
        k = t.index(conn)
        return strip(" ".join(t[:k])), strip(" ".join(t[k + 1:]))
    return None


def endpoints(ty):
    h, a = head_args(ty)
    if h is None or len(a) < 2:
        return None
    return h, a[-2], a[-1], a[:-2]


def classify(rec):
    """Roles of a definition from its statement record: a list of (role, details)."""
    binders = rec.get("binders", [])
    concl = rec.get("conclusion", "")
    explicit = [b for b in binders if b.get("explicit") and b.get("role") == "variable"]
    e = endpoints(concl)
    roles = []
    # map and comap: (f : X ⟶ Y) (A : L … X) : L … Y
    hc, ac = head_args(concl)
    if hc is not None and ac:
        for A in explicit:
            hA, aA = head_args(A["type"])
            if hA != hc or len(aA) != len(ac) or hA == "→":
                continue
            diff = [k for k in range(len(ac)) if aA[k] != ac[k]]
            if len(diff) != 1:
                continue
            x, y = aA[diff[0]], ac[diff[0]]
            for f in explicit:
                ef = endpoints(f["type"])
                if f is A or ef is None or ef[0] == hA:
                    continue
                if (ef[1], ef[2]) == (x, y):
                    roles.append(("map", {"acting": ef[0], "family": hc, "acting_head": f.get("head")}))
                elif (ef[1], ef[2]) == (y, x):
                    roles.append(("comap", {"acting": ef[0], "family": hc, "acting_head": f.get("head")}))
            # along the order of the index: `restrict (x : F U) (h : V ≤ U) : F V` is a `comap` along
            # `≤` (a presheaf on a poset), `extend (x : F U) (h : U ≤ V) : F V` a `map`
            for h in binders:
                t = tokens(strip(h["type"]))
                if h is A or h.get("role") == "instance" or len(t) != 3 or t[1] not in ORDER_RELS:
                    continue
                if (t[0], t[2]) == (y, x):
                    roles.append(("comap", {"acting": t[1], "family": hc, "acting_head": t[1]}))
                elif (t[0], t[2]) == (x, y):
                    roles.append(("map", {"acting": t[1], "family": hc, "acting_head": t[1]}))
        if roles:
            return roles
    # a monad on a type constructor `M`, `α` a type variable of the declaration: unit `(a : α) : M α`,
    # `bind (m : M α) (f : α → M β) : M β`, `join (m : M (M α)) : M α`
    types = {b["name"] for b in binders if b.get("role") == "type"}
    if hc is not None and ac and not is_infix(hc) and hc != "→" and ac[-1] in types:
        tys = [strip(b["type"]) for b in explicit]
        if tys == [ac[-1]]:
            return [("unit", {})]
        heads = [head_args(t) for t in tys]
        if len(tys) == 1 and heads[0][0] == hc and heads[0][1][:-1] == ac[:-1] \
                and heads[0][1][-1] == strip(concl):
            return [("join", {})]
        if len(tys) == 2:
            for m, k in ((0, 1), (1, 0)):
                hm, am = heads[m]
                if hm == hc and am[:-1] == ac[:-1] and am[-1] in types and am[-1] != ac[-1] \
                        and heads[k] == ("→", [am[-1], strip(concl)]):
                    return [("bind", {})]
    if e is None:
        return roles
    # a function as a morphism, `deterministic (f : α → β) (hf : Measurable f) : Kernel α β`: the other
    # explicit arguments are about `f`
    if not is_infix(e[0]):
        for F in explicit:
            if head_args(F["type"]) == ("→", [e[1], e[2]]) and all(
                    F["name"] and F["name"] in tokens(b["type"]) for b in explicit if b is not F):
                return [("of_function", {})]
    H, src, tgt, _ = e
    homs = [b for b in explicit if (endpoints(b["type"]) or (None,))[0] == H]
    others = [b for b in explicit if b not in homs]
    objects_only = all(b["name"] and (b["name"] in src or b["name"] in tgt) for b in others)
    if not homs and objects_only:
        if src == tgt:
            roles.append(("id", {}))
        for conn in ("×", "⊕"):
            ps, pt = split_conn(src, conn), split_conn(tgt, conn)
            if ps and pt and ps == (pt[1], pt[0]):
                roles.append(("swap" + conn, {}))
            if conn == "×" and pt and pt == (src, src):
                roles.append(("copy", {}))
            if conn == "⊕" and ps and ps == (tgt, tgt):
                roles.append(("codiagonal", {}))
            if ps and tgt in ps and conn == "×":
                roles.append(("projection", {}))
            # an injection into a sum, or into a biproduct written `×` (additive families)
            if pt and src in pt and pt != (src, src):
                roles.append(("injection" + conn, {}))
            if ps and pt:
                l1 = split_conn(ps[0], conn)
                r2 = split_conn(pt[1], conn)
                if l1 and r2 and (l1[0], l1[1], ps[1]) == (pt[0], r2[0], r2[1]):
                    roles.append(("associator" + conn, {}))
            for side in (ps, pt):
                if side and (UNIT.match(side[0]) or UNIT.match(side[1])):
                    other = tgt if side is ps else src
                    if other in side:
                        roles.append(("unitor" + conn, {}))
        if UNIT.match(tgt) and not UNIT.match(src):
            roles.append(("discard", {}))
    if len(homs) == 1 and objects_only:
        _, s1, t1, _ = endpoints(homs[0]["type"])
        if (s1, t1) == (tgt, src) and s1 != t1:
            roles.append(("inverse", {}))
    # a converse that swaps two arguments other than the last two: `Matrix m n α → Matrix n m α`
    if not roles and len(explicit) == 1:
        hA, aA = head_args(explicit[0]["type"])
        if hA == H and len(aA) == len(ac):
            diff = [k for k in range(len(ac)) if aA[k] != ac[k]]
            if len(diff) == 2 and (aA[diff[0]], aA[diff[1]]) == (ac[diff[1]], ac[diff[0]]):
                roles.append(("inverse", {}))
    if len(homs) == 2 and objects_only:
        (_, s1, t1, _), (_, s2, t2, _) = (endpoints(b["type"]) for b in homs)
        if (t2 == s1 and (s2, t1) == (src, tgt)) or (t1 == s2 and (s1, t2) == (src, tgt)):
            roles.append(("comp", {}))
        for conn in ("×", "⊕"):
            if split_conn(src, conn) == (s1, s2) and split_conn(tgt, conn) == (t1, t2):
                roles.append(("tensor" + conn, {}))
        if s1 == s2 == src and split_conn(tgt, "×") == (t1, t2):
            roles.append(("pairing", {}))
        for conn in ("×", "⊕"):
            if t1 == t2 == tgt and split_conn(src, conn) == (s1, s2):
                roles.append(("copairing" + conn, {}))
    return roles


def resolve(head, ns, ids):
    """Constant named by a printed head inside namespace `ns`, if the dataset has it."""
    if head is None or is_infix(head):
        return head
    parts = ns.split(".") if ns else []
    for k in range(len(parts), -1, -1):
        cand = ".".join(parts[:k] + [head])
        if cand in ids:
            return cand
    return head


# --- probes ---------------------------------------------------------------------------------------

def probe_names(ds, args):
    suffixes, defs = collections.defaultdict(set), collections.defaultdict(set)
    for i in range(ds.n):
        if ds.in_scope(i, args.scope) and "." in ds.name[i]:
            suffixes[ns_of(ds.name[i])].add(last(ds.name[i]))
            if ds.kind[i] == "definition":
                defs[ns_of(ds.name[i])].add(last(ds.name[i]))
    rows = []
    for ns, suf in suffixes.items():
        for sig, spec in NAME_SIGNATURES.items():
            # operations are definitions: `refl`, `symm`, `trans` theorems make a relation, not a groupoid
            if not spec["ops"] <= defs[ns]:
                continue
            laws = spec["laws"] & suf
            rows.append({"namespace": ns, "signature": sig, "laws_present": sorted(laws),
                         "laws_absent": sorted(spec["laws"] - suf)})
    rows.sort(key=lambda r: (-len(r["laws_absent"]), r["namespace"]))
    return rows, suffixes


def probe_shapes(ds, args, stmt):
    fam = collections.defaultdict(lambda: collections.defaultdict(list))
    maps = []
    for name, rec in stmt.items():
        i = ds.id.get(name)
        if i is None or ds.kind[i] != "definition" or not ds.in_scope(i, args.scope):
            continue
        for role, info in classify(rec):
            if role == "id" and not ID_HINT.search(last(name)) or role == "unit" and not UNIT_HINT.match(last(name)):
                continue
            if role in ("map", "comap"):
                # format 2 records the head constants (`conclusionHead`, binders' `head`): exact keys
                key = rec.get("conclusionHead") or resolve(info["family"], ns_of(name), ds.id)
                act = info.get("acting_head") or resolve(info["acting"], ns_of(name), ds.id)
                fam[key][role].append(name)
                maps.append({"decl": name, "role": role, "family": key, "acting": act})
            else:
                # a morphism type `H X Y`, or a monad's `M α`
                h = head_args(rec["conclusion"])[0]
                fam[rec.get("conclusionHead") or resolve(h, ns_of(name), ds.id)][role].append(name)
    out = []
    for key, roles in fam.items():
        acting = sorted({m["acting"] for m in maps if m["family"] == key})
        out.append({"family": key, "roles": {r: sorted(v) for r, v in sorted(roles.items())},
                    "acting": acting, "along": {m["decl"]: m["acting"] for m in maps if m["family"] == key}})
    out.sort(key=lambda r: (-len(r["roles"]), r["family"]))
    return out


def theorem_users(ds, ids):
    """Theorems whose statement mentions any of `ids`."""
    s = set()
    for i in ids:
        s.update(int(j) for j in ds.into("statement", i) if ds.kind[j] == "theorem")
    return s


def family_roles(ds, f, fams):
    """A family's operations by role (ids); for maps along morphisms, also the acting morphisms'
    composition and identity, as `act.comp` and `act.id`: by name, then by shape for a named family.
    Along an order the acting morphisms are proofs of `≤`, found by lemma names instead."""
    roles = {r: {ds.id[d] for d in decls if d in ds.id} for r, decls in f["roles"].items()}
    for act in f["acting"]:
        if act in ORDER_RELS:
            continue
        cn, iname = INFIX_HOMS.get(act, (act + ".comp", act + ".id"))
        comp = {ds.id[c] for c in (cn, act + ".trans") if c in ds.id}
        idd = {ds.id[c] for c in (iname, act + ".refl") if c in ds.id}
        if act in ds.id and act in fams:
            comp |= {ds.id[d] for d in fams[act]["roles"].get("comp", []) if d in ds.id}
            idd |= {ds.id[d] for d in fams[act]["roles"].get("id", []) if d in ds.id}
        roles.setdefault("act.comp", set()).update(comp)
        roles.setdefault("act.id", set()).update(idd)
    return roles


def probe_interactions(ds, shapes):
    fams = {f["family"]: f for f in shapes}
    rows = []
    for f in shapes:
        roles = family_roles(ds, f, fams)
        pairs = list(REQUIRED_PAIRS)
        if f["acting"]:
            pairs += MAP_PAIRS
        users = {r: theorem_users(ds, ids) for r, ids in roles.items() if ids}
        cells = []
        for a, b in pairs:
            if a in users and b in users:
                cells.append({"pair": [a, b], "theorems": len(users[a] & users[b])})
        # along an order: `restrict_restrict` (composition) and `restrict_self` (identity), by name
        for role in ("map", "comap"):
            along = [d for d in f["roles"].get(role, []) if f.get("along", {}).get(d) in ORDER_RELS and d in ds.id]
            if not along:
                continue
            comp = idd = 0
            for d in along:
                r = re.escape(last(d))
                for t in theorem_users(ds, {ds.id[d]}):
                    tl = last(ds.name[t])
                    comp += bool(re.search(r + ".*" + r, tl) or re.search(r + r"_(trans|comp)(_|$)", tl))
                    idd += bool(re.search(r + r"_(refl|rfl|self|id|le_refl|le_rfl|eq_self|eq_id)(_|$)", tl))
            cells += [{"pair": [role, "act.comp"], "theorems": comp}, {"pair": [role, "act.id"], "theorems": idd}]
        # a pair counted twice (along morphisms and along the order): the larger count
        merged = {}
        for c in cells:
            k = tuple(c["pair"])
            merged[k] = max(merged.get(k, 0), c["theorems"])
        cells = [{"pair": list(k), "theorems": v} for k, v in merged.items()]
        if cells:
            rows.append({"family": f["family"], "cells": cells,
                         "gaps": [c["pair"] for c in cells if c["theorems"] == 0]})
    rows.sort(key=lambda r: (-len(r["gaps"]), r["family"]))
    return rows


def probe_leak(ds, shapes, args):
    generic = ds.in_degree("term") > args.generic_degree
    rows = []
    for f in shapes:
        if f["family"] not in ds.id:  # infix heads (`→ₗ[·]`, `⟶`) gather unrelated families
            continue
        ops = {ds.id[d] for decls in f["roles"].values() for d in decls if d in ds.id}
        own = tuple({f["family"] + "."} | {ns_of(ds.name[o]) + "." for o in ops})
        impl = set()
        for o in ops:
            impl.update(int(j) for j in ds.out("term", o))
        impl -= ops
        # implementation = definitions and theorems the operations are built from, outside the family's
        # own API; instances, classes and structures are typing glue, not implementation
        impl = {j for j in impl if not generic[j] and ds.package[j] not in ("lean4", "batteries")
                and ds.kind[j] in ("definition", "theorem") and not AUX.search(ds.name[j])
                and not ds.name[j].startswith(own)}
        thms = theorem_users(ds, ops)
        leaked = collections.Counter()
        leaky = 0
        for t in thms:
            extra = (set(int(j) for j in ds.out("term", t)) & impl) - set(int(j) for j in ds.out("statement", t))
            if extra:
                leaky += 1
                leaked.update(extra)
        if thms:
            rows.append({"family": f["family"], "theorems": len(thms), "leaky": leaky,
                         "leak": round(leaky / len(thms), 3),
                         "leaked": [[ds.name[j], c] for j, c in leaked.most_common(8)]})
    rows.sort(key=lambda r: (-r["leaky"], r["family"]))
    return rows


# lemmas that restate a definition (`dgCompZero_def : dgCompZero f g = dgComp f g _`): a proof using one
# unfolds the definition
UNFOLDING = ("_def", "_def'", "_eq_def", "_eq")


def inline_sites(ds, o, generic, defeq=True):
    """Where proofs re-derive inline what `o` lacks: theorems whose proofs use a lemma about a
    definition `o` is built from (its `base`), reached through an unfolding lemma of `o` (channel
    `def`), or, with `defeq`, about `o` without the base in their statement (channel `defeq`). The
    lemmas so used are the API `o` lacks, and the sites are what a refactor adding it rewrites.
    Returns (base, unfolding lemmas, {lemma: {channel: sites}})."""
    ids = lambda i, which: {int(j) for j in ds.out(which, i)}
    base = {j for j in ids(o, "term") - ids(o, "statement") if j != o and ds.kind[j] == "definition"
            and not generic[j] and ds.package[j] not in ("lean4", "batteries") and not AUX.search(ds.name[j])}
    if not base:
        return base, set(), {}
    name = ds.name[o]
    unfold = {ds.id[name + s] for s in UNFOLDING if name + s in ds.id and ds.kind[ds.id[name + s]] == "theorem"}
    cands = {(int(t), "def") for u in unfold for t in ds.into("term", u)}
    if defeq:
        cands |= {(int(t), "defeq") for t in ds.into("statement", o) if ds.kind[int(t)] == "theorem"
                  and not ids(int(t), "statement") & base}
    about = {}

    def about_base(L):
        if L not in about:
            st = ids(L, "statement")
            about[L] = (ds.kind[L] == "theorem" and bool(st & base) and o not in st and L not in unfold
                        and not ds.name[L].endswith(("_def", "_def'", "_eq_def")))
        return about[L]

    # the definition's own API: theorems next to it named after it (`dgCompZero_add`, `add_dgCompZero`)
    own = re.compile(r"(^|_)" + re.escape(last(name)) + r"(_|$)")
    ns = ns_of(name)
    sites = collections.defaultdict(lambda: collections.defaultdict(set))
    for t, channel in cands:
        tn = ds.name[t]
        if t in unfold or (ns_of(tn) in (ns, name) and own.search(last(tn))):
            continue
        used = ids(t, "term")
        # seeing through `o` definitionally, not discharging a hypothesis of `o`'s own API: a lemma
        # about `AEMeasurable` next to `map_apply_of_aemeasurable` does not count
        hyp = set()
        if channel == "defeq":
            for A in used:
                st = ids(A, "statement")
                if o in st:
                    hyp |= st & base
        for L in used:
            if about_base(L) and (channel == "def" or ids(L, "statement") & base - hyp):
                sites[L][channel].add(t)
    return base, unfold, sites


def probe_inline(ds, shapes, args):
    """`inline_sites` for the operations of the families (both channels) and for every definition of
    the project with an unfolding lemma (channel `def`)."""
    generic = ds.in_degree("term") > args.generic_degree
    ops = {ds.id[d]: f["family"] for f in shapes for v in f["roles"].values() for d in v
           if d in ds.id and ds.scope[ds.id[d]] == "project"}
    for nm, i in ds.id.items():
        if nm.endswith(UNFOLDING) and ds.kind[i] == "theorem":
            for s in UNFOLDING:
                o = ds.id.get(nm[:-len(s)]) if nm.endswith(s) else None
                if o is not None and o not in ops and ds.kind[o] == "definition" and ds.in_scope(o, args.scope):
                    ops[o] = None
    rows = []
    for o, fam in ops.items():
        base, unfold, sites = inline_sites(ds, o, generic, defeq=fam is not None)
        every = {t for v in sites.values() for ts in v.values() for t in ts}
        if len(every) < 2:
            continue
        lemmas = sorted(sites.items(), key=lambda kv: -sum(map(len, kv[1].values())))
        rows.append({"op": ds.name[o], "family": fam, "base": sorted(ds.name[b] for b in base),
                     "unfolding": sorted(ds.name[u] for u in unfold), "sites": len(every),
                     "modules": len({ds.module[t] for t in every}),
                     "lemmas": [{"lemma": ds.name[L], "def": len(v.get("def", ())), "defeq": len(v.get("defeq", ()))}
                                for L, v in lemmas[:10]]})
    rows.sort(key=lambda r: (-r["sites"], r["op"]))
    return rows


# --- consumers: the proofs a missing law would serve -------------------------------------------------

# a family's extensionality: a proof applying it to a morphism two operations build compares their data
EXT_NAME = re.compile(r"^(ext|ext'|ext_iff|hext|ext_\w+|\w+_ext|\w*_injective|\w*_inj|\w*_inj_iff)$")
PRIVATE = re.compile(r"^_private\.(?:[^.]+\.)*?0\.")


def consumer_sites(ds, roles, pair, ext, generic, home=()):
    """The declarations whose term (proofs included) uses operations of both roles of `pair`, a gap of
    `interactions`: no theorem's statement relates the two, so each of these handles their interaction
    without a law. Strong sites show that they re-derive the law in place:
      ext     they use the family's extensionality (`ext`, `ext_iff`, `…_injective`): the equation
              between two morphisms the operations build is checked on their data (not for a gap
              with the acting morphisms' identity or composition, which turn up in any term);
      below   they use the law one level down: a lemma relating one operation, or a definition only it
              is built from (its `base`, as in `inline`), to what only the other is built from
              (`dgComp_dgId` for the unit law of `dgCompZero f g := dgComp f g _`), and shaped like a
              law: the project's definitions it mentions are in the namespaces `home` of the family
              and its operations. `dgComp_coneRotateHom_coneRotateInv`, which says that two given
              morphisms are inverse, mentions them, from another namespace: proofs that a
              composite is an identity mention composition and identity without a unit law.
    Weak sites only mention both operations, possibly with an unfolding lemma (`unfold`) or a lemma
    about each operation (`lemmas`): a functor's `map_id` and `map_comp` fields, or a lemma computing
    a component of a composite, look like that. A site with the evidence of a strong one is
    inherited when its evidence is also in the body of a definition it uses (`via`): either it
    re-derives the law itself and uses that definition, or the definition's proof is copied into its
    term by unfolding (`dsimp`); the sources tell. A site with no source (`generated`, by `@[simps]`
    or `@[reassoc]`, marked by `annotate_consumers`) is weak.
    Returns {site: {label: [lemmas or definitions]}}."""
    A, B = roles[pair[0]], roles[pair[1]]
    ops = A | B
    ids = lambda i, which: {int(j) for j in ds.out(which, i)}
    users = lambda S: {int(t) for x in S for t in ds.into("term", x)}
    unfold = {ds.id[ds.name[x] + s] for x in ops for s in UNFOLDING if ds.name[x] + s in ds.id}
    # the acting morphisms' identity and composition (`id`, `LinearMap.comp`) turn up in any term, and
    # any equation about the family may be proved by extensionality: no evidence there
    acting = any(r.startswith("act.") for r in pair)

    def base(S):
        out = set()
        for x in S:
            out |= {j for j in ids(x, "term") - ids(x, "statement") if j not in ops and ds.kind[j] == "definition"
                    and not generic[j] and ds.package[j] not in ("lean4", "batteries")
                    and not AUX.search(ds.name[j])}
        return out

    bA, bB = base(A), base(B)
    # what only one side is built from: a definition both are built from relates neither to the other
    sideA, sideB = A | (bA - bB), B | (bB - bA)
    stmt = {}

    def about(L):
        if L not in stmt:
            stmt[L] = ids(L, "statement") if ds.kind[L] == "theorem" and L not in unfold else set()
        return stmt[L]

    own = sideA | sideB | bA | bB
    home = set(home) | {ns_of(ds.name[x]) for x in ops}

    def below(L):
        st = about(L)
        return (bool(st & sideA) and bool(st & sideB) and not (st & A and st & B) and bool(st & (bA ^ bB))
                and not any(ds.kind[j] == "definition" and ds.scope[j] == "project" and j not in own
                            and ns_of(ds.name[j]) not in home for j in st))

    terms = {}

    def term(i):
        if i not in terms:
            terms[i] = ids(i, "term")
        return terms[i]

    out = {}
    for t in (users(A) & users(B)) - ops - unfold:
        if AUX.search(PRIVATE.sub("", ds.name[t])):
            continue
        used = term(t) - {t}
        ev = {}
        if used & ext and not acting:
            ev["ext"] = sorted(used & ext)
        bl = sorted(L for L in used if below(L))
        if bl:
            ev["below"] = bl
        if used & unfold:
            ev["unfold"] = sorted(used & unfold)
        if any(about(L) & A for L in used) and any(about(L) & B for L in used):
            ev["lemmas"] = []
        if derives(ev):
            proof = set(ev.get("ext", [])) | set(bl)
            # a definition's body, not an instance's: every proof about the morphisms uses the instance
            via = sorted(D for D in used if ds.kind[D] == "definition" and D not in ops and proof <= term(D))
            if via:
                ev["via"] = via[:3]
        out[t] = ev
    return out


def derives(ev):
    return ("ext" in ev or "below" in ev) and "generated" not in ev


def strong(ev):
    return derives(ev) and "via" not in ev


def inherited(ev):
    return derives(ev) and "via" in ev


def family_consumers(ds, f, fams, gaps, ext_by_ns, generic):
    """`consumer_sites` for each gap of one family: {pair: {site: evidence}}."""
    roles = family_roles(ds, f, fams)
    ext = ext_by_ns.get(f["family"], set())
    return {tuple(p): consumer_sites(ds, roles, p, ext, generic, {f["family"]}) for p in gaps
            if roles.get(p[0]) and roles.get(p[1])}


def annotate_consumers(ds, found):
    """Mark the strong sites with no source as generated, and read the roadmap of every site and
    operation: {name: roadmap}. `found` is a list of (family, `family_consumers`)."""
    names = {ds.name[t] for _, g in found for s in g.values() for t in s}
    if "source" in ds.facet_files:
        sourced = set(ds.facet("source", keep=names.__contains__))
        for _, g in found:
            for sites in g.values():
                for t, ev in sites.items():
                    if derives(ev) and ds.name[t] not in sourced:
                        ev["generated"] = []
    names |= {d for f, _ in found for v in f["roles"].values() for d in v}
    return {n: r["roadmap"] for n, r in (ds.facet("roadmap", keep=names.__contains__) or {}).items()}


def evidence_text(ds, ev):
    """`below: dgComp_dgId; unfold: dgCompZero_def`."""
    return "; ".join(f"{k}: {', '.join(last(PRIVATE.sub('', ds.name[i])) for i in v)}" if v else k
                     for k, v in ev.items()) or "mention"


def ext_lemmas(ds):
    """Extensionality lemmas by namespace."""
    out = collections.defaultdict(set)
    for nm, i in ds.id.items():
        if ds.kind[i] == "theorem" and EXT_NAME.match(last(nm)):
            out[ns_of(nm)].add(i)
    return out


def probe_consumers(ds, shapes, inter, args):
    """For each family of the project with interaction gaps: the declarations that would use the
    missing laws (`consumer_sites`), strong when they re-derive one in place, and the roadmaps they
    belong to (the dataset's `roadmap` facet, when it has one): what makes adding a law a refactor of
    existing proofs, or a step towards a roadmap's target, rather than API without users."""
    fams = {f["family"]: f for f in shapes}
    generic = ds.in_degree("term") > args.generic_degree
    ext_by_ns = ext_lemmas(ds)
    found = []
    for r in inter:
        f = fams.get(r["family"])
        if not r["gaps"] or f is None or r["family"] not in ds.id:  # infix heads gather unrelated families
            continue
        if args.scope == "project" and ds.scope[ds.id[r["family"]]] != "project":
            continue
        per_gap = family_consumers(ds, f, fams, r["gaps"], ext_by_ns, generic)
        if any(per_gap.values()):
            found.append((f, per_gap))
    area = annotate_consumers(ds, found)
    rows = []
    for f, per_gap in found:
        cells = []
        for pair, sites in per_gap.items():
            order = lambda cls: sorted((t for t, ev in sites.items() if cls(ev)), key=lambda t: (ds.module[t], ds.name[t]))
            st, inh = order(strong), order(inherited)
            weak = order(lambda ev: not derives(ev))
            cells.append({"pair": list(pair), "strong": len(st), "inherited": len(inh), "weak": len(weak),
                          "modules": len({ds.module[t] for t in st}),
                          "roadmaps": collections.Counter(area[ds.name[t]] for t in st
                                                          if ds.name[t] in area).most_common(),
                          "sites": [[ds.name[t], evidence_text(ds, sites[t])] for t in st[:30]],
                          "inherited_sites": [[ds.name[t], evidence_text(ds, sites[t])] for t in inh[:10]],
                          "weak_sites": [[ds.name[t], evidence_text(ds, sites[t])] for t in weak[:5]]})
        every = lambda cls: {t for s in per_gap.values() for t, ev in s.items() if cls(ev)}
        ops_area = collections.Counter(area[d] for v in f["roles"].values() for d in v if d in area)
        rows.append({"family": f["family"], "strong": len(every(strong)),
                     "inherited": len(every(inherited) - every(strong)),
                     "weak": len(every(lambda ev: not derives(ev)) - every(derives)),
                     "roadmap": ops_area.most_common(1)[0][0] if ops_area else None,
                     "gaps": sorted(cells, key=lambda c: -c["strong"])})
    rows.sort(key=lambda r: (-r["strong"], -r["inherited"], -r["weak"], r["family"]))
    return rows


def print_consumers(ds, family, report_path, args):
    """Every consumer site of one family's gaps, with its evidence, module and roadmap: the
    checklist of a refactor that adds the laws. The family's roles and gaps come from a report."""
    res = json.loads(Path(report_path).read_text())
    fams = {f["family"]: f for f in res.get("shapes", [])}
    gaps = {r["family"]: r["gaps"] for r in res.get("interactions", [])}
    if family not in fams:
        sys.exit(f"{family}: no family of that name in {report_path}")
    generic = ds.in_degree("term") > args.generic_degree
    per_gap = family_consumers(ds, fams[family], fams, gaps.get(family, []), ext_lemmas(ds), generic)
    area = annotate_consumers(ds, [(fams[family], per_gap)])
    if not per_gap:
        print(f"{family}: no interaction gap")
    for pair, sites in per_gap.items():
        print(f"\n{family}: {' and '.join(pair)} ({sum(map(strong, sites.values()))} strong, "
              f"{sum(map(inherited, sites.values()))} inherited, {sum(not derives(ev) for ev in sites.values())} weak)")
        cls = lambda ev: "strong" if strong(ev) else "inherited" if inherited(ev) else "weak"
        for t, ev in sorted(sites.items(), key=lambda kv: (not strong(kv[1]), not inherited(kv[1]), ds.module[kv[0]],
                                                           ds.name[kv[0]])):
            print(f"  {cls(ev):9} {PRIVATE.sub('', ds.name[t])} ({ds.kind[t]}, "
                  f"{ds.module[t]}{', ' + area[ds.name[t]] if ds.name[t] in area else ''})\n"
                  f"            {evidence_text(ds, ev)}")


def check_cases(cases_path, report_path):
    """Whether a report finds the known cases of a benchmark (`benchmark/mathlib-cases.json`): for each
    structure of the catalogue, a family's roles, an operator's laws, a pattern's laws, an instance,
    a restriction."""
    res = json.loads(Path(report_path).read_text())
    fams = {f["family"]: f for f in res.get("shapes", [])}
    ops = {r["operator"]: r for r in res.get("operators", [])}
    pats = {(k, r["decl"]): r for k, rows in res.get("patterns", {}).items() for r in rows}
    restr = {r["restriction"] for r in res.get("gluing", [])}
    inst = {c for v in res.get("instances", {}).values() for c, _ in v}
    found = collections.Counter()
    print("| Structure | Case | Expected | Found |\n| --- | --- | --- | --- |")
    for c in json.loads(Path(cases_path).read_text())["cases"]:
        e = c["expect"]
        if "tier" in e:
            verdict, got = "tier 2", e["note"]
        elif "roles" in e:
            have = set(fams.get(e["family"], {}).get("roles", {}))
            miss = [r for r in e["roles"] if r not in have]
            verdict, got = ("✓" if not miss else "✗"), (f"missing {', '.join(miss)}" if miss else "all roles")
        elif "operator" in e:
            r = ops.get(e["operator"])
            miss = [l for l in e["laws"] if not r or l not in r["laws"]]
            verdict, got = ("✓" if r and not miss else "✗"), ("not found" if not r else
                                                              f"missing {', '.join(miss)}" if miss else "all laws")
        elif "pattern" in e:
            r = pats.get((e["pattern"], e["decl"]))
            miss = [l for l in e.get("laws", []) if not r or l not in r["laws"]]
            verdict, got = ("✓" if r and not miss else "✗"), ("not found" if not r else
                                                              f"missing {', '.join(miss)}" if miss else "found")
        elif "instance" in e:
            verdict, got = ("✓" if e["instance"] in inst else "✗"), ""
        else:
            rows_ = [r for r in res.get("gluing", []) if r["restriction"] == e["restriction"]]
            ok = bool(rows_) and (not e.get("locality") or any(r["locality"] or r["gluing"] for r in rows_))
            got = ", ".join(x for r in rows_ for x in (r["locality"] + r["gluing"])[:2]) if e.get("locality") else ""
            verdict = "✓" if ok else "✗"
        found[verdict] += 1
        what = ", ".join(f"{k}: {v}" if not isinstance(v, list) else f"{k}: {', '.join(v)}" for k, v in e.items()
                         if k not in ("note", "tier"))
        print(f"| {c['structure']} | {c['case']} | {what} | {verdict} {got} |")
    print(f"\n{found['✓']} found, {found['✗']} missed, {found['tier 2']} left to tier 2")


def print_sites(ds, name, args):
    """Every site of `inline_sites` for the definition `name`, by lemma: a refactor's checklist."""
    if name not in ds.id:
        sys.exit(f"{name}: not in the dataset")
    base, unfold, sites = inline_sites(ds, ds.id[name], ds.in_degree("term") > args.generic_degree)
    print(f"{name}: built from {', '.join(sorted(ds.name[b] for b in base)) or 'nothing found'}; "
          f"unfolding lemmas: {', '.join(sorted(ds.name[u] for u in unfold)) or 'none'}")
    for L, v in sorted(sites.items(), key=lambda kv: -sum(map(len, kv[1].values()))):
        print(f"\n{ds.name[L]}")
        for channel in ("def", "defeq"):
            for t in sorted(v.get(channel, ()), key=lambda t: (ds.module[t], ds.name[t])):
                print(f"  [{channel}] {ds.module[t]}: {ds.name[t]}")


# --- patterns: structures read from one definition's shape and its lemmas' names --------------------

GRADE_TYPES = {"NNReal", "ℝ≥0", "ℝ", "Real", "ENNReal", "ℝ≥0∞", "ℕ", "ℤ", "ℚ"}
PAIRING_HINT = re.compile(r"(?i)^(inner|dotProduct|pairing|\w*Pairing|\w*pairing|\w*Form|bilin\w*)$")
TERNARY_HINT = re.compile(r"(?i)indep|separat|dsep")
UNIT_NAMES = {"of", "X", "ι", "mk", "single", "C", "pure", "η"}
# how an action's composition law combines the two parameters (`op m (op n x) = op (m * n) x`); the
# datasets record a projection by its structure (`Min` for `⊓`, also on sets)
COMBINE = ("HMul", "HAdd", "Mul", "Add", "Min", "Max", "Inter", "Union", "HSMul", "HVAdd", "Function.comp")


def arrow_join(types):
    return " → ".join(f"({t})" if ("→" in tokens(t) and t is not types[-1]) else t for t in types)


def tensor_factors(s):
    """`A ⊗ B`, `A × B` or `TensorProduct R A B` -> (A, B)."""
    for conn in ("⊗", "×"):
        if (f := split_conn(s, conn)):
            return f
    h, a = head_args(s)
    return (a[-2], a[-1]) if h in ("TensorProduct", "TensorProduct.{u_1}") and len(a) >= 3 else None


def probe_patterns(ds, stmt, shapes, args):
    """Structures that one definition's type shows, with the laws its lemmas' names state: an action
    of a monoid (`op m (op n x) = op (m * n) x` as `op_op`), a predicate graded by a constant
    (`LipschitzWith K f`), a map between two families of morphisms (a functor), a `lift` out of a
    free object or quotient, currying (a closed structure), a filter (and its transitivity), a
    pairing, a ternary relation (independence)."""
    out = collections.defaultdict(list)
    exists = lambda n: n in ds.id and ds.kind[ds.id[n]] == "theorem"
    users = lambda i: [ds.name[int(t)] for t in ds.into("statement", i) if ds.kind[int(t)] == "theorem"]
    fam_comp = {f["family"]: f["roles"] for f in shapes if "comp" in f["roles"]}
    combine = {ds.id[c] for c in COMBINE if c in ds.id}
    combines = lambda t: bool(combine & {int(j) for j in ds.out("statement", ds.id[t])})

    def named(name, *forms):
        """Theorems named `forms` around the definition `name` (`{n}` its last component)."""
        ns, n = ns_of(name), last(name)
        hits = []
        for form in forms:
            for c in (f"{ns}.{form.format(n=n)}" if ns else form.format(n=n), f"{name}.{form.format(n=n)}"):
                if exists(c):
                    hits.append(c)
        return sorted(set(hits))

    def row(pattern, name, laws, **extra):
        laws = {k: v for k, v in laws.items()}
        laws = {k: list(dict.fromkeys(v)) for k, v in laws.items()}
        out[pattern].append(dict({"decl": name, "laws": {k: v[:3] for k, v in laws.items() if v},
                                  "gaps": [k for k, v in laws.items() if not v]}, **extra))

    for name, rec in stmt.items():
        i = ds.id.get(name)
        if i is None or ds.kind[i] != "definition" or not ds.in_scope(i, args.scope) or AUX.search(name):
            continue
        bs = [b for b in rec.get("binders", []) if b.get("explicit") and b.get("role") != "hypothesis"]
        types = [strip(b["type"]) for b in bs]
        concl = strip(rec.get("conclusion", ""))
        short = last(name)
        # an action: `op (m : M) (x : X) … : X`, with `op_op` (composition)
        for j in range(len(bs)):
            rest = arrow_join(types[j + 1:] + [concl])
            xs = [k for k in range(j + 1) if types[k] == rest and bs[k].get("role") == "variable"]
            ms = [k for k in range(j + 1) if k not in xs and types[k] != rest and bs[k].get("role") == "variable"]
            if xs and ms and (comp := [t for t in named(name, "{n}_{n}") if combines(t)]):
                row("action", name, {"composition": comp, "identity": named(
                    name, "{n}_top", "{n}_one", "{n}_zero", "{n}_univ", "{n}_id", "{n}_refl", "{n}_self")},
                    acting=types[ms[0]], on=rest, binders={"acting": bs[ms[0]]["name"], "object": bs[xs[0]]["name"]})
                break
        # a predicate graded by a constant: `P (K : ℝ≥0) (f : α → β) : Prop`
        if concl == "Prop" and len(bs) >= 2 and types[0] in GRADE_TYPES and "→" in tokens(types[-1]):
            row("graded", name, {"composition": named(name, "comp", "{n}_comp"),
                                 "identity": named(name, "id", "{n}_id", "const"),
                                 "monotone": named(name, "weaken", "mono", "mono_const", "of_le")},
                binders={"grade": bs[0]["name"], "map": bs[-1]["name"]} if len(bs) == 2 else {})
        # a ternary relation named like an independence
        if concl == "Prop" and TERNARY_HINT.search(short):
            same = collections.Counter(types)
            if same and same.most_common(1)[0][1] >= 3:
                row("ternary", name, {"symmetry": named(name, "symm", "{n}_comm", "{n}_symm"),
                                      "monotone": named(name, "mono", "of_le", "{n}_of_le", "mono_left", "mono_right")})
        # a pairing
        if PAIRING_HINT.match(short) and len(bs) >= 2 and concl != "Prop" and types[-1] == types[-2] \
                and types[-1] != concl:
            row("pairing", name, {"additive": named(name, "{n}_add", "add_{n}", "{n}_add_left", "{n}_add_right"),
                                  "homogeneous": named(name, "{n}_smul", "smul_{n}", "{n}_smul_left", "{n}_smul_right"),
                                  "symmetric": named(name, "{n}_comm", "{n}_symm", "{n}_swap")},
                binders={"left": bs[-2]["name"], "right": bs[-1]["name"]})
        # a filter, and its transitivity (`eventually_eventually_nhds`)
        if head_args(concl)[0] == "Filter":
            ev = [u for u in users(i) if "EventuallyEq" in u or "eventuallyEq" in u]
            row("filter", name, {"transitive": named(name, "eventually_eventually_{n}", "{n}.eventually_eventually")
                                 + [n for n in (f"eventually_eventually_{short}", f"Filter.eventually_eventually_{short}")
                                    if exists(n)],
                                 "eventual equality": ev})
        # currying: `(f : H (A ⊗ B) C) : H A (H B C)`, or the bundled `H (A ⊗ B) C ⟶ H A (H B C)`
        for src, tgt in ([(types[-1], concl)] if types else []) + [tuple(endpoints(concl)[1:3])
                                                                    if endpoints(concl) else (None, None)]:
            e1, e2 = (endpoints(src) if src else None), (endpoints(tgt) if tgt else None)
            if e1 and e2 and e1[0] == e2[0] and (ab := tensor_factors(e1[1])) and ab[0] == e2[1] \
                    and (e3 := endpoints(e2[2])) and e3[0] == e1[0] and (e3[1], e3[2]) == (ab[1], e1[2]):
                un = name.rsplit(".", 1)[0] + "." + short.replace("curry", "uncurry") if "." in name else ""
                row("curry", name, {"uncurry": named(name, "uncurry_{n}", "{n}_uncurry")},
                    uncurry=un if un in ds.id else None, binder=bs[-1]["name"] if types and src == types[-1] else None)
                break
        # a map from the morphisms of one family to those of another: a functor
        if bs and bs[0].get("role") == "variable" and (e1 := endpoints(types[0])) and (e2 := endpoints(concl)):
            a = e1[0] if e1[0] == "→" else (resolve(e1[0], ns_of(name), ds.id))
            b = rec.get("conclusionHead") or resolve(e2[0], ns_of(name), ds.id)
            if a != b and b in fam_comp and (a == "→" or a in fam_comp):
                cb = {ds.id[d] for d in fam_comp[b].get("comp", []) if d in ds.id}
                ib = {ds.id[d] for d in fam_comp[b].get("id", []) if d in ds.id}
                ca = {ds.id["Function.comp"]} if a == "→" and "Function.comp" in ds.id else \
                    {ds.id[d] for d in fam_comp.get(a, {}).get("comp", []) if d in ds.id}
                tu = theorem_users(ds, {i})
                row("functor", name, {"composition": sorted(ds.name[t] for t in tu & theorem_users(ds, cb)
                                                            & theorem_users(ds, ca))[:3] if cb and ca else [],
                                      "identity": sorted(ds.name[t] for t in tu & theorem_users(ds, ib))[:3] if ib else []},
                    source=a, target=b, binder=bs[0]["name"], same_objects=(e1[1], e1[2]) == (e2[1], e2[2]))
        # a lift out of a free object or quotient: `lift (f : α → M) : H (F α) M`, or `(α → M) ≃ (F α →* M)`
        forms = []
        if bs and (ef := endpoints(types[0])) and (ec := endpoints(concl)) and ec[2] == ef[2] and ec[1] != ef[1] \
                and head_args(ec[1])[0] not in (None, ef[1]):
            forms.append(ec[1])
        h, a2 = head_args(concl)
        if h and h.startswith("≃") and len(a2) == 2 and (ef := endpoints(a2[0])) and (ec := endpoints(a2[1])) \
                and ec[2] == ef[2] and ec[1] != ef[1]:
            forms.append(ec[1])
        if forms and short in ("lift", "aeval", "eval₂Hom", "desc", "extend", "liftHom", "liftAlgHom", "liftRingHom"):
            unit = [t for t in users(i) if last(t).startswith(short + "_") and
                    any(last(ds.name[int(j)]) in UNIT_NAMES for j in ds.out("statement", ds.id[t]))]
            fh = head_args(forms[0])[0] or ""
            ext = [n for n in (f"{fh}.ext_hom", f"{fh}.hom_ext", f"{fh}.algHom_ext", f"{fh}.ringHom_ext", f"{ns_of(name)}.hom_ext",
                               f"{name}.ext", f"{ns_of(name)}.ext_hom") if exists(n)]
            row("universal", name, {"unit": unit[:3], "uniqueness": ext}, free=forms[0])
    for k in out:
        out[k].sort(key=lambda r: (len(r["gaps"]), r["decl"]))
    return dict(out)


def heads_class(cname, concl):
    """Whether a conclusion is an instance of `cname` itself, not a statement that merely mentions it."""
    toks = tokens(strip(concl))
    if not toks:
        return False
    return (re.sub(r"\.\{[^}]*\}$", "", toks[0]).split(".")[-1] == cname.split(".")[-1]
            or (cname == "CategoryTheory.Functor" and "⥤" in toks)
            or (cname == "CategoryTheory.Adjunction" and "⊣" in toks))


def probe_instances(ds, families, stmt=None):
    """families: key -> set of operation ids. Returns key -> [[class, decl], ...]. With the statement
    facet, the class must head the declaration's conclusion."""
    owner = collections.defaultdict(set)
    for key, ops in families.items():
        for o in ops:
            owner[o].add(key)
    found = collections.defaultdict(set)
    for cname in CLASSES:
        c = ds.id.get(cname)
        if c is None:
            continue
        for d in ds.into("statement", c):
            if ds.kind[int(d)] not in match_kinds(cname):  # a theorem about a category is no instance
                continue
            if stmt is not None and ds.name[int(d)] in stmt and not heads_class(cname, stmt[ds.name[int(d)]].get("conclusion", "")):
                continue
            for o in ds.out("term", int(d)):
                for key in owner.get(int(o), ()):
                    found[key].add((cname, ds.name[int(d)]))
    return {k: sorted(map(list, v)) for k, v in found.items()}


def predicate_domain(ty):
    """`D` for a predicate type `D → Prop` (after any binders: `{R S} → … → (R →+* S) → Prop`)."""
    parts = split_arrows(strip(ty))
    return strip(parts[-2]) if len(parts) >= 2 and parts[-1] == "Prop" else None


def split_arrows(s):
    """The top-level pieces of `A → B → C`."""
    out, cur = [], []
    for tok in tokens(s):
        if tok == "→":
            out.append(" ".join(cur))
            cur = []
        else:
            cur.append(tok)
    return out + [" ".join(cur)]


# the laws of a nucleus j on predicates or sets (a Lawvere-Tierney topology): monotone, inflationary
# (p ≤ j p), idempotent (j (j p) = j p), and preserving meets (j (p ⊓ q) = j p ⊓ j q). Its fixed points
# are the sheaves: `Locally` on processes, by stopping times
NUCLEUS = ("monotone", "inflationary", "idempotent", "meets")


def probe_operators(ds, stmt, args):
    """Closure-like operators (named so) on sets or predicates, and which nucleus laws theorems state."""
    meet = {ds.id[c] for c in MEET_CONSTS if c in ds.id}
    order = {ds.id[c] for c in ORDER_CONSTS if c in ds.id}
    rows = []
    for name in stmt:
        i = ds.id.get(name)
        if i is None or ds.kind[i] != "definition" or not ds.in_scope(i, args.scope):
            continue
        if not OPERATOR_HINT.match(last(name)):
            continue
        # an operator maps a set or predicate to one of the same type, possibly curried: `Locally p 𝓕 X P`
        # is a predicate on `X`, as `p` is (a predicate binder may be recorded as a type binder)
        rec = stmt[name]
        exp = [b for b in rec.get("binders", []) if b.get("explicit") and b.get("role") != "instance"]
        types = [strip(b["type"]) for b in exp]
        concl = strip(rec.get("conclusion", ""))
        domains = {d for t in types if (d := predicate_domain(t))}
        if not (concl in types or (concl == "Prop" and (domains & set(types) or any(t.endswith("→ Prop")
                                                                                 for t in types)))):
            continue
        s_ = last(name)
        s_ = s_[:1].lower() + s_[1:]
        twice = re.compile(re.escape(s_) + r".*" + re.escape(s_), re.I)
        inflating = {f"subset_{s_}", f"le_{s_}", f"self_le_{s_}", f"{s_}_of", "of_prop", "of_self"}
        thms = [int(t) for t in ds.into("statement", i) if ds.kind[int(t)] == "theorem"]
        laws = collections.Counter()
        for t in thms:
            st = {int(j) for j in ds.out("statement", t)}
            tl = last(ds.name[t])
            if meet & st:
                laws["meets"] += 1
            if order & st or re.search(r"(^|_)mono(tone)?(_|$)", tl):
                laws["monotone"] += 1
            if tl in inflating or (ns_of(ds.name[t]) == name and tl in ("of_prop", "of_self", "of")):
                laws["inflationary"] += 1
            if twice.search(tl):
                laws["idempotent"] += 1
        rows.append({"operator": name, "theorems": len(thms), "laws": {k: laws[k] for k in NUCLEUS if laws[k]},
                     "gaps": [k for k in NUCLEUS if not laws[k]]})
    rows.sort(key=lambda r: (len(r["gaps"]), -r["theorems"], r["operator"]))
    return rows


# a cover in a statement: the pieces' supremum or union, or a covering sieve
COVER = re.compile(r"⨆|⋃|\biSup\b|\biUnion\b|\bsSup\b|\bsUnion\b|Covering|IsCover|\bcover")


def gluing_kind(rec, r):
    """`locality` or `gluing` for a theorem with a hypothesis about the restrictions (named `r`) of an
    element to every piece of a cover, and a conclusion about the element itself, else None."""
    hyps = [b["type"] for b in rec.get("binders", []) if b.get("role") != "instance"]
    concl = strip(rec.get("conclusion", ""))
    named = re.compile(r"(?<![\w'])" + re.escape(r) + r"(?![\w'])")
    if not COVER.search(" ".join(hyps + [concl])):
        return None
    # as an iff: a property on the whole cover iff on every piece (`aestronglyMeasurable_iUnion_iff`)
    t = tokens(concl)
    if "↔" in t:
        k = t.index("↔")
        sides = [strip(" ".join(t[:k])), strip(" ".join(t[k + 1:]))]
        if any(sd.startswith("∀") and named.search(sd) for sd in sides) and all(named.search(sd) for sd in sides):
            return "locality"
    pieces = [h for h in hyps if strip(h).startswith("∀") and named.search(h)]
    if not pieces:
        return None
    if concl.startswith("∃"):
        return "gluing"
    return None if named.search(concl) else "locality"


def probe_gluing(ds, shapes, args, actions=()):
    """For the restrictions along an order (`comap` along `≤` or `⊆`, a presheaf on a poset): theorems
    with a hypothesis about every restriction of an element to the pieces of a cover (`∀ i, P (x.restrict
    (h i))`, the cover `⨆ i, U i = U`) and a conclusion about the element itself: locality (`P x`,
    `x = y`) or gluing (`∃ x, …`). A presheaf with both is a sheaf candidate."""
    restr = {d: f["family"] for f in shapes for d in f["roles"].get("comap", [])
             if d in ds.id and f.get("along", {}).get(d) in ORDER_RELS}
    # and the actions of sets (`Measure.restrict`, `Set.indicator`): restriction to a piece
    restr.update({r["decl"]: r.get("on", "") for r in actions
                  if head_args(r.get("acting", ""))[0] in ("Set", "Finset", "TopologicalSpace.Opens") and r["decl"] in ds.id})
    cand = collections.defaultdict(set)
    for d in restr:
        for t in ds.into("statement", ds.id[d]):
            if ds.kind[int(t)] == "theorem":
                cand[ds.name[int(t)]].add(d)
    keep = lambda n: n in cand
    recs = ds.facet("statement", keep=keep)
    if recs is None and "signature" in ds.facet_files:
        recs = {n: r for n, r in ((n, statement_from_signature(r))
                                  for n, r in ds.facet("signature", keep=keep).items()) if r}
    rows = collections.defaultdict(lambda: {"locality": [], "gluing": []})
    for t, ops in cand.items():
        rec = (recs or {}).get(t)
        for d in ops if rec else ():
            kind = gluing_kind(rec, last(d))
            if kind:
                rows[(restr[d], d)][kind].append(t)
    out = [{"family": fam, "restriction": d, "locality": sorted(v["locality"]), "gluing": sorted(v["gluing"])}
           for (fam, d), v in rows.items()]
    # the restrictions with neither: presheaves on a poset, no sheaf condition stated
    seen = {r["restriction"] for r in out}
    out += [{"family": fam, "restriction": d, "locality": [], "gluing": []} for d, fam in restr.items() if d not in seen]
    out.sort(key=lambda r: (-(bool(r["locality"]) + bool(r["gluing"])), -len(r["locality"]) - len(r["gluing"]),
                            r["family"]))
    return out


def probe_parallel(ds, suffixes, args):
    from scipy import sparse
    nss = [ns for ns, s in suffixes.items() if len(s) >= args.min_ns_decls]
    df = collections.Counter(s for ns in nss for s in suffixes[ns])
    vocab = {s: k for k, s in enumerate(s for s, c in df.items() if 2 <= c <= args.max_df)}
    rows_i, cols_i = [], []
    for r, ns in enumerate(nss):
        for s in suffixes[ns]:
            if s in vocab:
                rows_i.append(r)
                cols_i.append(vocab[s])
    m = sparse.csr_matrix((np.ones(len(rows_i), dtype=np.int32), (rows_i, cols_i)), shape=(len(nss), len(vocab)))
    sizes = np.asarray(m.sum(axis=1)).ravel()
    inter = (m @ m.T).tocoo()
    neigh = collections.defaultdict(list)
    for a, b, c in zip(inter.row, inter.col, inter.data):
        if a < b and c >= args.min_shared:
            j = c / (sizes[a] + sizes[b] - c)
            if j >= args.min_jaccard:
                neigh[a].append((j, b))
                neigh[b].append((j, a))
    out = []
    for a, nb in neigh.items():
        nb.sort(reverse=True)
        nb = nb[:8]
        if len(nb) < 3:
            continue
        cnt = collections.Counter(s for _, b in nb for s in suffixes[nss[b]] if s in vocab)
        need = max(3, math.ceil(2 * len(nb) / 3))
        gaps = sorted(s for s, c in cnt.items() if c >= need and s not in suffixes[nss[a]])
        if gaps:
            out.append({"namespace": nss[a], "neighbours": [[nss[b], round(float(j), 2)] for j, b in nb[:5]],
                        "absent": gaps})
    out.sort(key=lambda r: (-len(r["absent"]), r["namespace"]))
    groups = collections.defaultdict(list)
    for i in range(ds.n):
        if (ds.kind[i] == "theorem" and ds.meaning[i] and ds.in_scope(i, args.scope)
                and not last(ds.name[i]).startswith("inst")):  # Prop-class instances repeat by design
            groups[ds.meaning[i]].append(ds.name[i])
    dups = sorted((sorted(v) for v in groups.values()
                   if len(v) > 1 and len({ns_of(x) for x in v}) > 1), key=lambda v: (-len(v), v))
    return out, dups


def probe_docstrings(ds, args):
    doc = ds.facet("docstring", keep=lambda n: (i := ds.id.get(n)) is not None and ds.in_scope(i, args.scope)) or {}
    by_ns = collections.defaultdict(collections.Counter)
    for name, rec in doc.items():
        i = ds.id.get(name)
        if i is None or not ds.in_scope(i, args.scope):
            continue
        for m in DOC_KEYWORDS.finditer(rec.get("text", "")):
            by_ns[ns_of(name)][m.group(1).lower()] += 1
    rows = [{"namespace": ns, "keywords": dict(c.most_common(6)), "total": sum(c.values())}
            for ns, c in by_ns.items()]
    rows.sort(key=lambda r: (-r["total"], r["namespace"]))
    return rows


def rank(ds, shapes, inter, leak, inst, names, parallel, args_scope="project"):
    """score = (2 · interaction gaps + 2 · [category without instance] + ½ · min(5, absent law names)
                + ½ · min(5, names absent among parallel namespaces)) · log₂(2 + users) · (1 + leak).
    Interaction gaps come from edges and weigh more than name hints."""
    by_inter = {r["family"]: r for r in inter}
    by_leak = {r["family"]: r for r in leak}
    rows = []
    for f in shapes:
        key = f["family"]
        if key not in ds.id:  # infix heads gather unrelated families
            continue
        if ds.scope[ds.id[key]] != "project" and args_scope == "project":
            continue  # an upstream family: its own composition and identity are upstream, unclassified
        ops = {ds.id[d] for v in f["roles"].values() for d in v if d in ds.id}
        users = len({int(j) for o in ops for j in ds.into("statement", o)})
        gaps = len(by_inter.get(key, {}).get("gaps", []))
        no_inst = int("comp" in f["roles"] and "id" in f["roles"] and key not in inst)
        lk = by_leak.get(key, {}).get("leak", 0.0)
        score = 2 * (gaps + no_inst) * math.log2(2 + users) * (1 + lk)
        if score > 0:
            rows.append({"family": key, "kind": "shape", "score": round(score, 2), "roles": sorted(f["roles"]),
                         "gaps": by_inter.get(key, {}).get("gaps", []), "instance_absent": bool(no_inst),
                         "users": users, "leak": lk})
    pgaps = {r["namespace"]: len(r["absent"]) for r in parallel}
    for r in names:
        ns = r["namespace"]
        members = [i for i in (ds.id.get(f"{ns}.{s}") for s in NAME_SIGNATURES[r["signature"]]["ops"]) if i is not None]
        users = len({int(j) for o in members for j in ds.into("statement", o)})
        gaps = (min(5, len(r["laws_absent"])) + min(5, pgaps.get(ns, 0))) / 2
        no_inst = int(r["signature"] == "category" and ns not in inst)
        score = (gaps + 2 * no_inst) * math.log2(2 + users)
        if score > 0:
            rows.append({"family": ns, "kind": "names:" + r["signature"], "score": round(score, 2),
                         "gaps": r["laws_absent"], "parallel_absent": pgaps.get(ns, 0),
                         "instance_absent": bool(no_inst), "users": users})
    rows.sort(key=lambda r: -r["score"])
    return rows


# --- report ---------------------------------------------------------------------------------------

def markdown(res, top):
    L = [f"# Structure probes: {res['meta']['library']} {res['meta']['commit']}", "",
         f"Scope `{res['meta']['scope']}`; statement facet: {res['meta']['statement_facet']}.", ""]

    def table(title, header, rows):
        L.extend([f"## {title}", "", "| " + " | ".join(header) + " |", "|" + " --- |" * len(header)])
        L.extend("| " + " | ".join(str(c).replace("|", "\\|") for c in row) + " |" for row in rows[:top])
        L.append("")

    table("Ranking", ["family", "kind", "score", "gaps", "no instance", "users", "consumers"],
          [[r["family"], r["kind"], r["score"], ", ".join("–".join(g) if isinstance(g, list) else g
                                                         for g in r["gaps"]) or "", r["instance_absent"],
            r["users"], r.get("consumers", "")] for r in res["ranking"]])
    table("Families by shape", ["family", "roles", "acting"],
          [[f["family"], ", ".join(f"{r}: {len(v)}" for r, v in f["roles"].items()), ", ".join(f["acting"])]
           for f in res.get("shapes", [])])
    table("Interaction gaps", ["family", "pairs with no theorem"],
          [[r["family"], ", ".join("–".join(g) for g in r["gaps"])] for r in res.get("interactions", []) if r["gaps"]])
    table("Leak", ["family", "theorems", "leaky", "most leaked"],
          [[r["family"], r["theorems"], r["leaky"], ", ".join(f"{n} ({c})" for n, c in r["leaked"][:4])]
           for r in res.get("leak", [])])
    table("Inline uses", ["definition", "family", "sites", "modules", "lemmas reached by unfolding it (def/defeq sites)"],
          [[r["op"], r["family"] or "", r["sites"], r["modules"],
            ", ".join(f"{l['lemma']} ({l['def']}/{l['defeq']})" for l in r["lemmas"][:4])] for r in res.get("inline", [])])
    table("Consumers", ["family", "roadmap", "strong", "inherited", "weak", "by gap (strong/inherited/weak)",
                        "strong sites (evidence)"],
          [[r["family"], r["roadmap"] or "", r["strong"], r["inherited"], r["weak"],
            ", ".join(f"{'–'.join(c['pair'])} {c['strong']}/{c['inherited']}/{c['weak']}" for c in r["gaps"]
                      if c["strong"] or c["inherited"] or c["weak"]),
            "; ".join(f"{last(PRIVATE.sub('', n))} ({ev})" for c in r["gaps"] for n, ev in c["sites"][:2])]
           for r in res.get("consumers", [])])
    for pattern, rows_ in sorted(res.get("patterns", {}).items()):
        table(f"Pattern: {pattern}", ["definition", "laws stated", "not stated"],
              [[r["decl"], "; ".join(f"{k}: {', '.join(v)}" for k, v in r["laws"].items()), ", ".join(r["gaps"])]
               for r in rows_])
    table("Name signatures", ["namespace", "signature", "absent"],
          [[r["namespace"], r["signature"], ", ".join(r["laws_absent"])] for r in res["names"]])
    table("Existing instances", ["family", "class: declaration"],
          [[k, "; ".join(f"{c}: {d}" for c, d in v[:3])] for k, v in sorted(res["instances"].items())])
    table("Operators", ["operator", "theorems", "nucleus laws stated (theorems)", "not stated"],
          [[r["operator"], r["theorems"], ", ".join(f"{k} ({v})" for k, v in r["laws"].items()), ", ".join(r["gaps"])]
           for r in res.get("operators", [])])
    table("Restriction and gluing", ["family", "restriction", "locality theorems", "gluing theorems"],
          [[r["family"], r["restriction"], ", ".join(r["locality"][:3]) + (f" and {len(r['locality']) - 3} more"
                                                                             if len(r["locality"]) > 3 else ""),
            ", ".join(r["gluing"][:3]) + (f" and {len(r['gluing']) - 3} more" if len(r["gluing"]) > 3 else "")]
           for r in res.get("gluing", [])])
    table("Parallel namespaces", ["namespace", "absent", "neighbours"],
          [[r["namespace"], ", ".join(r["absent"][:8]), ", ".join(n for n, _ in r["neighbours"][:3])]
           for r in res["parallel"]])
    table("Equal statements under different names", ["names"], [[", ".join(v[:4])] for v in res["duplicates"]])
    table("Docstring keywords", ["namespace", "keywords"],
          [[r["namespace"], ", ".join(f"{k} {c}" for k, c in r["keywords"].items())] for r in res["docstrings"]])
    return "\n".join(L)


def run(args):
    ds = Dataset(args.dataset)
    # only definitions and instances are classified; theorems are read through the edges
    wanted = lambda n: (i := ds.id.get(n)) is not None and ds.kind[i] in ("definition", "instance")
    stmt, source = ds.facet("statement", keep=wanted), "statement"
    if stmt is None and "signature" in ds.facet_files:
        sig = ds.facet("signature", keep=wanted)
        stmt = {n: r for n, r in ((n, statement_from_signature(r)) for n, r in sig.items()) if r}
        source = "signature (fallback: binder roles guessed)"
    lib = ds.meta["library"]
    res = {"meta": {"library": lib.get("package"), "commit": lib.get("commit", "")[:7], "scope": args.scope,
                    "statement_facet": source if stmt is not None else False, "decls": ds.n}}
    names, suffixes = probe_names(ds, args)
    res["names"] = names
    fam_ops = {}
    for r in names:
        fam_ops.setdefault(r["namespace"], set()).update(i for i in (ds.id.get(f"{r['namespace']}.{s}")
                                                         for s in NAME_SIGNATURES[r["signature"]]["ops"]) if i is not None)
    shapes = []
    if stmt is not None:
        shapes = probe_shapes(ds, args, stmt)
        res["shapes"] = shapes
        for f in shapes:
            fam_ops.setdefault(f["family"], set()).update(ds.id[d] for v in f["roles"].values() for d in v if d in ds.id)
        res["interactions"] = probe_interactions(ds, shapes)
        res["leak"] = probe_leak(ds, shapes, args)
        res["operators"] = probe_operators(ds, stmt, args)
        res["patterns"] = probe_patterns(ds, stmt, shapes, args)
        res["gluing"] = probe_gluing(ds, shapes, args, res["patterns"].get("action", []))
    res["inline"] = probe_inline(ds, shapes, args)
    if shapes:
        res["consumers"] = probe_consumers(ds, shapes, res["interactions"], args)
    res["instances"] = probe_instances(ds, fam_ops, stmt)
    res["parallel"], res["duplicates"] = probe_parallel(ds, suffixes, args)
    res["docstrings"] = probe_docstrings(ds, args)
    res["ranking"] = rank(ds, shapes, res.get("interactions", []), res.get("leak", []), res["instances"],
                          names, res["parallel"], args.scope)
    used = {r["family"]: r["strong"] for r in res.get("consumers", [])}
    for r in res["ranking"]:
        r["consumers"] = used.get(r["family"], 0)
    return res


def self_test():
    def roles(binders, concl, types=()):
        return sorted(r for r, _ in classify({"binders": [
            {"explicit": False, "role": "type", "name": t, "type": "Type"} for t in types] + [
            {"explicit": True, "role": "variable", "name": n, "type": t} for n, t in binders],
            "conclusion": concl}))
    assert head_args("Kernel α (β × γ)") == ("Kernel", ["α", "β × γ"])
    assert head_args("E →L[𝕜] F") == ("→L[·]", ["E", "F"])
    assert head_args("α × β ≃ᵐ β × α") == ("≃ᵐ", ["α × β", "β × α"])
    assert roles([("g", "Isogeny W₂ W₃"), ("f", "Isogeny W₁ W₂")], "Isogeny W₁ W₃") == ["comp"]
    assert roles([], "Kernel α α") == ["id"]
    assert roles([("κ", "Kernel α β"), ("η", "Kernel γ δ")], "Kernel (α × γ) (β × δ)") == ["tensor×"]
    assert roles([], "Kernel α (α × α)") == ["copy"]
    assert roles([], "Kernel α Unit") == ["discard"]
    assert roles([], "Kernel (α × β) (β × α)") == ["swap×"]
    assert roles([], "(α × β) × γ ≃ᵐ α × β × γ") == ["associator×"]
    assert roles([("e", "α ≃ β")], "β ≃ α") == ["inverse"]
    assert roles([("f", "Comodule.Hom R C M N"), ("A", "Subcomodule R C M")], "Subcomodule R C N") == ["map"]
    assert roles([("m", "α → β"), ("F", "Filter β")], "Filter α") == ["comap"]
    assert roles([("κ", "Kernel α β"), ("η", "Kernel α γ")], "Kernel α (β × γ)") == ["pairing"]
    assert roles([("a", "α")], "Measure α", "α") == ["unit"]
    assert roles([("m", "Measure α"), ("f", "α → Measure β")], "Measure β", "αβ") == ["bind"]
    assert roles([("m", "Measure (Measure α)")], "Measure α", "α") == ["join"]
    assert roles([("f", "α → β"), ("m", "Measure α")], "Measure β", "αβ") == ["map"]
    assert roles([("f", "α → β"), ("hf", "Measurable f")], "Kernel α β", "αβ") == ["of_function"]
    assert roles([("M", "Matrix m n α")], "Matrix n m α") == ["inverse"]
    assert roles([("n", "ℕ"), ("a", "α")], "List α", "α") == []
    assert roles([("x", "F U"), ("h", "V ≤ U")], "F V") == ["comap"]
    assert roles([("x", "F U"), ("h", "U ⊆ V")], "F V") == ["map"]
    assert predicate_domain("(ι → Ω → E) → Prop") == "ι → Ω → E"
    rec = lambda hyps, c: {"binders": [{"type": h, "role": "variable"} for h in hyps], "conclusion": c}
    cover = "⨆ i, U i = W"
    assert gluing_kind(rec([cover, "∀ (i : ι), P (x.restrict ⋯)"], "P x"), "restrict") == "locality"
    assert gluing_kind(rec([cover, "∀ (i : ι), (x.restrict ⋯) = y.restrict ⋯"], "x = y"), "restrict") == "locality"
    assert gluing_kind(rec([cover, "∀ (i j : ι), (s i).restrict ⋯ = (s j).restrict ⋯"],
                           "∃ x, ∀ (i : ι), x.restrict ⋯ = s i"), "restrict") == "gluing"
    assert gluing_kind(rec(["∀ (i : ι), P (x.restrict ⋯)"], "P x"), "restrict") is None
    assert gluing_kind(rec([], "P (μ.restrict (⋃ i, s i)) ↔ ∀ (i : ι), P (μ.restrict (s i))"), "restrict") == "locality"
    assert predicate_domain("{R S : Type u} → [inst : CommRing R] → (R →+* S) → Prop") == "R →+* S"
    sig = {"text": "TauCeti.Isogeny.comp.{u_1} {F : Type u_1} [Field F] {W₁ W₂ W₃ : WeierstrassCurve.Affine F}\n"
                   "  (ψ : TauCeti.Isogeny W₂ W₃) (φ : TauCeti.Isogeny W₁ W₂) : TauCeti.Isogeny W₁ W₃",
           "refs": [[131, 146, "TauCeti.Isogeny"]]}
    sig["refs"] = [[sig["text"].rindex("TauCeti.Isogeny"), sig["text"].rindex("TauCeti.Isogeny") + 15, "TauCeti.Isogeny"]]
    r = statement_from_signature(sig)
    assert [b["name"] for b in r["binders"] if b["explicit"]] == ["ψ", "φ"], r
    assert r["conclusionHead"] == "TauCeti.Isogeny" and classify(r) == [("comp", {})], r
    # consumers: a family `F` with `trans` built from `G.comp` and `symm` from `G.inv`
    class Fake:
        def __init__(self, decls, stmt, term):
            self.name, self.kind = [n for n, _ in decls], [k for _, k in decls]
            self.id = {n: i for i, n in enumerate(self.name)}
            n = self.n = len(decls)
            self.scope, self.package, self.module = ["project"] * n, ["P"] * n, ["M"] * n
            self.e = {w: [{self.id[x] for x in m.get(nm, [])} for nm in self.name]
                      for w, m in (("statement", stmt), ("term", term))}

        def out(self, which, i):
            return sorted(self.e[which][i])

        def into(self, which, i):
            return [j for j, v in enumerate(self.e[which]) if i in v]

    ops = ["F.trans", "F.symm"]
    fake = Fake([(n, "definition") for n in ["F.trans", "F.symm", "G.comp", "G.inv", "H.special", "D"]]
                + [(n, "theorem") for n in ["F.ext", "G.comp_inv", "G.comp_inv_special", "F.trans_x", "F.symm_x",
                                            "t1", "t2", "t3", "t4", "t5"]],
                {"G.comp_inv": ["G.comp", "G.inv"], "G.comp_inv_special": ["G.comp", "G.inv", "H.special"],
                 "F.trans_x": ["F.trans", "G.comp"], "F.symm_x": ["F.symm", "G.inv"]},
                {"F.trans": ["G.comp"], "F.symm": ["G.inv"], "t1": ops + ["F.ext"], "t2": ops + ["G.comp_inv"],
                 "t3": ops + ["F.trans_x", "F.symm_x"], "D": ops + ["G.comp_inv"], "t4": ops + ["G.comp_inv", "D"],
                 "t5": ops + ["G.comp_inv_special"]})
    got = consumer_sites(fake, {"comp": {0}, "inverse": {1}}, ("inverse", "comp"), {fake.id["F.ext"]},
                         np.zeros(fake.n, bool), {"F"})
    cls = {fake.name[t]: "strong" if strong(ev) else "inherited" if inherited(ev) else "weak" for t, ev in got.items()}
    assert cls == {"t1": "strong", "t2": "strong", "D": "strong", "t4": "inherited", "t3": "weak", "t5": "weak"}, cls
    assert "lemmas" in got[fake.id["t3"]] and got[fake.id["t4"]]["via"] == [fake.id["D"]], got
    print("self-test passed")


def main():
    args = parse()
    if args.self_test:
        return self_test()
    if args.check:
        return check_cases(*args.check)
    if args.sites and args.dataset:
        return print_sites(Dataset(args.dataset), args.sites, args)
    if args.consumers and args.dataset:
        return print_consumers(Dataset(args.dataset), *args.consumers, args)
    if not args.dataset or not args.out:
        sys.exit("--dataset and --out are required")
    res = run(args)
    Path(args.out).write_text(json.dumps(res, ensure_ascii=False, indent=1))
    md = markdown(res, args.top)
    if args.md:
        Path(args.md).write_text(md)
    else:
        print(md)


if __name__ == "__main__":
    main()
