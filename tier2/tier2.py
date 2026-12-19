#!/usr/bin/env python3
"""Tier 2: the laws a family's structure calls for, stated in its own vocabulary and checked by Lean.

  python3 -I tier2/tier2.py generate --dataset DIR --probes PROBES.json --out WORK [--top 40]
  python3 -I tier2/tier2.py run --project CHECKOUT --work WORK [--jobs 2] [--timeout 1800]
  python3 -I tier2/tier2.py report --work WORK --probes PROBES.json --md REPORT.md

`generate` takes the top families of the ranking of `structure_probes.py` (those keyed by a type of
the project), fills the templates below with each family's operations, and writes one Lean file per
family: the imports, the checker (`Checker.lean`), and one `#law` line per law. Laws are written
with untyped binders; the checker infers the context. `run` checks the files with `lake env lean`
in a built checkout of the project at the dataset's commit, a family per process. `report` sets the
outcomes against the gaps tier 0 reported: a gap is confirmed when one of its laws is missing (proved
by `rfl`, `simp` or `ext <;> simp`, or not proved), refuted when every law of it is present.
"""
import argparse, collections, concurrent.futures, json, re, subprocess, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import structure_probes as sp  # noqa: E402

HERE = Path(__file__).resolve().parent


# --- a family, its operations, and how to apply them -------------------------------------------

class Op:
    """An operation: its name and its statement record (binders, conclusion)."""

    def __init__(self, name, rec):
        self.name, self.rec = name, rec
        self.explicit = [b for b in rec.get("binders", []) if b.get("explicit")]
        self.concl = rec.get("conclusion", "")

    def app(self, args):
        """The operation applied to `args` (binder index -> text), `_` for its other explicit binders."""
        parts = [args.get(k, "_") for k in range(len(self.explicit))]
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


class Family:
    def __init__(self, key, roles, ops, acting):
        self.key, self.roles, self.ops, self.acting = key, roles, ops, acting

    def has(self, *roles):
        return all(r in self.ops for r in roles)

    # composition, `a` after `b`; identity; inverse or dual
    def C(self, a, b):
        op = self.ops["comp"]
        hs = op.homs()
        first, second = (b, a) if op.diagrammatic() else (a, b)
        return op.app({hs[0]: first, hs[1]: second})

    def I(self):
        return self.ops["id"].app({})

    def V(self, a):
        op = self.ops["inverse"]
        return op.app({op.homs()[0]: a})

    # products and biproducts
    def P1(self):
        return self.ops["fst"].app({})

    def P2(self):
        return self.ops["snd"].app({})

    def L(self, f, g):
        op = self.ops["pairing"]
        hs = op.homs()
        swap = sp.split_conn(sp.endpoints(op.concl)[2], "×")[0] != sp.endpoints(op.explicit[hs[0]]["type"])[2]
        return op.app({hs[0]: g, hs[1]: f} if swap else {hs[0]: f, hs[1]: g})

    def IN1(self):
        return self.ops["inl"].app({})

    def IN2(self):
        return self.ops["inr"].app({})

    def D(self, f, g):
        op = self.ops["copairing×"]
        hs = op.homs()
        swap = sp.split_conn(sp.endpoints(op.concl)[1], "×")[0] != sp.endpoints(op.explicit[hs[0]]["type"])[1]
        return op.app({hs[0]: g, hs[1]: f} if swap else {hs[0]: f, hs[1]: g})

    # map and comap, along the acting morphisms
    def _map(self, role, f, A):
        op = self.ops[role]
        a, fi = map_binders(op)
        return op.app({a: A, fi: f})

    def M(self, f, A):
        return self._map("map", f, A)

    def CM(self, f, A):
        return self._map("comap", f, A)

    def AC(self, role, g, f):
        """Composition of the morphisms `role` acts along, `g` after `f`."""
        act = self.acting[role]
        if act["kind"] == "function":
            return f"({g} ∘ {f})"
        op = act["comp"]
        hs = op.homs()
        first, second = (f, g) if op.diagrammatic() else (g, f)
        return op.app({hs[0]: first, hs[1]: second})

    def AI(self, role):
        act = self.acting[role]
        return "id" if act["kind"] == "function" else act["id"].app({})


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


# --- the templates -------------------------------------------------------------------------------
# (template, law, roles it needs, statement, the tier 0 pair it tests)

LAWS = [
    ("category", "comp_assoc", ["comp"],
     lambda F: f"{F.C(F.C('?h', '?g'), '?f')} = {F.C('?h', F.C('?g', '?f'))}", None),
    ("category", "id_comp", ["comp", "id"], lambda F: f"{F.C(F.I(), '?f')} = ?f", ("comp", "id")),
    ("category", "comp_id", ["comp", "id"], lambda F: f"{F.C('?f', F.I())} = ?f", ("comp", "id")),
    ("groupoid or duality", "inv_inv", ["inverse"], lambda F: f"{F.V(F.V('?f'))} = ?f", None),
    ("groupoid or duality", "inv_comp", ["inverse", "comp"],
     lambda F: f"{F.V(F.C('?g', '?f'))} = {F.C(F.V('?f'), F.V('?g'))}", ("inverse", "comp")),
    ("groupoid or duality", "inv_id", ["inverse", "id"], lambda F: f"{F.V(F.I())} = {F.I()}", ("inverse", "id")),
    ("groupoid", "inv_comp_self", ["inverse", "comp", "id"],
     lambda F: f"{F.C(F.V('?f'), '?f')} = {F.I()}", ("inverse", "comp")),
    ("groupoid", "comp_inv_self", ["inverse", "comp", "id"],
     lambda F: f"{F.C('?f', F.V('?f'))} = {F.I()}", ("inverse", "comp")),
    ("map and comap", "map_id", ["map", "act:map"], lambda F: f"{F.M(F.AI('map'), '?A')} = ?A", ("map", "act.id")),
    ("map and comap", "map_comp", ["map", "act:map"],
     lambda F: f"{F.M(F.AC('map', '?g', '?f'), '?A')} = {F.M('?g', F.M('?f', '?A'))}", ("map", "act.comp")),
    ("map and comap", "comap_id", ["comap", "act:comap"],
     lambda F: f"{F.CM(F.AI('comap'), '?A')} = ?A", ("comap", "act.id")),
    ("map and comap", "comap_comp", ["comap", "act:comap"],
     lambda F: f"{F.CM(F.AC('comap', '?g', '?f'), '?A')} = {F.CM('?f', F.CM('?g', '?A'))}", ("comap", "act.comp")),
    ("map and comap", "gc", ["map", "comap"],
     lambda F: f"{F.M('?f', '?A')} ≤ ?B ↔ ?A ≤ {F.CM('?f', '?B')}", ("map", "comap")),
    ("map and comap", "map_comap_le", ["map", "comap"], lambda F: f"{F.M('?f', F.CM('?f', '?B'))} ≤ ?B", ("map", "comap")),
    ("map and comap", "le_comap_map", ["map", "comap"], lambda F: f"?A ≤ {F.CM('?f', F.M('?f', '?A'))}", ("map", "comap")),
    ("products", "fst_comp_lift", ["pairing", "fst", "comp"],
     lambda F: f"{F.C(F.P1(), F.L('?f', '?g'))} = ?f", ("projection", "pairing")),
    ("products", "snd_comp_lift", ["pairing", "snd", "comp"],
     lambda F: f"{F.C(F.P2(), F.L('?f', '?g'))} = ?g", ("projection", "pairing")),
    ("products", "lift_fst_snd", ["pairing", "fst", "snd", "id"],
     lambda F: f"{F.L(F.P1(), F.P2())} = {F.I()}", ("projection", "pairing")),
    ("products", "lift_comp", ["pairing", "comp"],
     lambda F: f"{F.C(F.L('?f', '?g'), '?h')} = {F.L(F.C('?f', '?h'), F.C('?g', '?h'))}", ("pairing", "comp")),
    ("biproducts", "desc_comp_inl", ["copairing×", "inl", "comp"],
     lambda F: f"{F.C(F.D('?f', '?g'), F.IN1())} = ?f", None),
    ("biproducts", "desc_comp_inr", ["copairing×", "inr", "comp"],
     lambda F: f"{F.C(F.D('?f', '?g'), F.IN2())} = ?g", None),
    ("biproducts", "fst_comp_inl", ["fst", "inl", "comp", "id"], lambda F: f"{F.C(F.P1(), F.IN1())} = {F.I()}", None),
    ("biproducts", "snd_comp_inr", ["snd", "inr", "comp", "id"], lambda F: f"{F.C(F.P2(), F.IN2())} = {F.I()}", None),
]


# --- generate --------------------------------------------------------------------------------------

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


# --- sameness: what "up to isomorphism" means for a family ------------------------------------------

def sides(stmt):
    """The two sides of a generated equation `lhs = rhs`, split at its top-level `=`."""
    t = sp.tokens(stmt)
    if t.count("=") != 1 or "≤" in t or "↔" in t:
        return None
    k = t.index("=")
    return " ".join(t[:k]), " ".join(t[k + 1:])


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


def upto_laws(F, S, strict):
    """The laws of level 1 (the equations `strict` that nothing proved, up to `S`) and of level 2 (`S`
    is an equivalence, compatible with the family's composition, `map` and `comap`)."""
    out = [("up to", f"{law}~{S.label}", S(*lr), pair) for law, lr, pair in strict]
    if S.kind == "iso":
        return out
    out += [("congruence", f"{S.label}:refl", S("?x", "?x"), None),
            ("congruence", f"{S.label}:symm", f"{S('?x', '?y')} → {S('?y', '?x')}", None),
            ("congruence", f"{S.label}:trans", f"{S('?x', '?y')} → {S('?y', '?z')} → {S('?x', '?z')}", None)]
    try:
        if F.has("comp"):
            out.append(("congruence", f"{S.label}:comp", f"{S('?f', '?f₁')} → {S('?g', '?g₁')} → "
                        f"{S(F.C('?g', '?f'), F.C('?g₁', '?f₁'))}", None))
        for role, M in (("map", F.M), ("comap", F.CM)):
            if F.has(role):
                out.append(("congruence", f"{S.label}:{role}",
                            f"{S('?A', '?B')} → {S(M('?f', '?A'), M('?f', '?B'))}", None))
    except (KeyError, IndexError, TypeError):
        pass
    return out


def generate(args):
    ds = sp.Dataset(args.dataset)
    probes = json.loads(Path(args.probes).read_text())
    shapes = {f["family"]: f for f in probes["shapes"]}
    chosen = [r["family"] for r in probes["ranking"]
              if r["kind"] == "shape" and r["family"] in ds.id and ds.scope[ds.id[r["family"]]] == "project"]
    chosen = chosen[:args.top]
    # every operation, and the compositions and identities they may act along
    names = {d for k in chosen for v in shapes[k]["roles"].values() for d in v}
    names |= {n for pair in sp.INFIX_HOMS.values() for n in pair}
    names |= {a + s for k in chosen for a in shapes[k]["acting"] for s in (".comp", ".trans", ".id", ".refl")}
    # declarations that may say two members of a family are the same, or give coherence isomorphisms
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
    only = None
    if args.only:
        prev = json.loads(Path(args.only).read_text())
        only = {(l["family"], l["law"]) for r in prev for l in r["laws"] if l.get("status") in args.status.split(",")}
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    plan = []
    for key in chosen:
        roles = shapes[key]["roles"]
        ops, acting = {}, {}
        for role, decls in roles.items():
            for d in decls:
                if d not in recs:
                    continue
                op = Op(d, recs[d])
                r = side(op, role) if role in ("projection", "injection×") else role
                ops.setdefault(r, op)
                if role in ("map", "comap") and role not in acting:
                    act = acting_ops(ds, recs, op)
                    if act:
                        acting[role] = act
        F = Family(key, roles, ops, acting)
        laws = []
        for template, law, needs, build, pair in LAWS:
            ok = all((n.split(":")[1] in acting) if n.startswith("act:") else F.has(n) for n in needs)
            if not ok:
                continue
            try:
                laws.append((template, law, build(F), pair))
            except (KeyError, IndexError, TypeError):
                continue
        if only is not None:
            laws = [x for x in laws if (key, x[1]) in only]
        same, coherence = [], []
        near = (key,) + ((sp.ns_of(key),) if sp.ns_of(key).count(".") >= 1 else ())
        for c in sorted(candidates[key]):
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
        if args.upto:
            strict = [(l, sides(st), p) for _, l, st, p in laws if sides(st)]
            laws = [x for S in same + [Sameness("iso")] for x in upto_laws(F, S, strict)]
        if not laws:
            plan.append({"family": key, "slug": None, "sameness": [[S.kind, S.op.name] for S in same],
                         "coherence": coherence, "laws": []})
            continue
        own_ops = sorted({op.name for op in ops.values() if op.name in ds.id and ds.scope[ds.id[op.name]] == "project"})
        # imports: the modules of the operations and of the theorems about them, most relevant first
        used = [ds.id[op.name] for op in ops.values() if op.name in ds.id]
        used += [ds.id[a[k].name] for a in acting.values() if a["kind"] == "hom" for k in ("comp", "id")
                 if a[k].name in ds.id]
        mods = collections.Counter()
        for o in used:
            mods[ds.module[o]] += 1000
            for t in ds.into("statement", o):
                if ds.kind[int(t)] == "theorem":
                    mods[ds.module[int(t)]] += 1
        own = [m for m in dict.fromkeys(ds.module[o] for o in used) if m]
        slug = re.sub(r"[^\w]", "_", key)
        for variant, imports in (("full", [m for m, _ in mods.most_common(args.max_imports) if m]), ("min", own)):
            text = "".join(f"import {m}\n" for m in imports) + "\n" + checker + "\n"
            unfold = "" if args.upto else ", ".join(own_ops)  # up to a sameness: no unfolding, to stay cheap
            text += "".join(f'#law "{key}" "{law}" [{unfold}] : {stmt}\n' for _, law, stmt, _ in laws)
            (out / f"{slug}.{variant}.lean").write_text(text)
        plan.append({"family": key, "slug": slug, "roles": sorted(ops), "acting": sorted(acting),
                     "sameness": [[S.kind, S.op.name] for S in same], "coherence": coherence,
                     "laws": [{"template": t, "law": l, "pair": p, "stmt": s} for t, l, s, p in laws]})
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
    base, upd = Path(args.base), Path(args.update)
    results = json.loads((base / "results.json").read_text())
    new = {(r["slug"], l["law"]): l for r in json.loads((upd / "results.json").read_text()) for l in r["laws"]}
    changed = 0
    for r in results:
        for k, l in enumerate(r["laws"]):
            if (r["slug"], l["law"]) in new:
                r["laws"][k] = new[(r["slug"], l["law"])]
                changed += 1
    (base / "results.json").write_text(json.dumps(results, ensure_ascii=False, indent=1))
    print(f"{changed} laws updated in {base / 'results.json'}")


# --- report ----------------------------------------------------------------------------------------

MISSING = {"derived", "rfl", "simp", "ext_simp", "unfold_simp", "unfold_exact", "unfold_ext_simp", "open"}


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
    status = collections.Counter()
    verdicts = collections.Counter()
    rows, gap_rows = [], []
    for r in sorted(results, key=lambda r: plan[r["slug"]]["family"]):
        fam = plan[r["slug"]]["family"]
        got = {l["law"]: l for l in r["laws"]}
        laws = plan[r["slug"]]["laws"]
        for l in laws:
            st = outcome(got.get(l["law"], {}))
            status[st] += 1
            rows.append([fam, l["law"], st, got.get(l["law"], {}).get("via", "")])
        for pair in gaps.get(fam, []):
            tested = [outcome(got[l["law"]]) for l in laws
                      if l["pair"] and tuple(l["pair"]) == pair and l["law"] in got]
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
               "unfold_simp": "no lemma states it; `simp` proves it once the family's operations are unfolded",
               "unfold_exact": "no lemma states it; `exact?` proves it once the family's operations are unfolded",
               "unfold_ext_simp": "no lemma states it; `ext <;> simp` proves it once the operations are unfolded",
               "open": "none of the tactics proves it: harder, or false (laws up to isomorphism)",
               "elab_error": "the statement does not elaborate: the law does not apply (no order, wrong binder)"}
    L = ["# Tier 2 on the top families", "",
         f"{len(results)} families, {sum(status.values())} laws.", "",
         "| Outcome | Laws | Meaning |", "| --- | --- | --- |"]
    L += [f"| {k} | {v} | {meaning.get(k, '')} |" for k, v in status.most_common()]
    L += ["", f"Tier 0 gaps: {verdicts['confirmed']} confirmed, {verdicts['refuted']} refuted, "
          f"{verdicts['untested']} not tested (no law of these templates applies)"
          + (f"; precision {verdicts['confirmed'] / decided:.0%}." if decided else "."), "",
          "| Family | Gap | Verdict | Outcomes of its laws |", "| --- | --- | --- | --- |"]
    L += ["| " + " | ".join(r) + " |" for r in gap_rows]
    L += ["", "| Family | Law | Outcome | Existing lemma |", "| --- | --- | --- | --- |"]
    L += ["| " + " | ".join(r) + " |" for r in rows]
    sample = work / "sample.json"
    if sample.exists():
        L += ["", "## Sample for judgement", "",
              "| # | Family | Law | Outcome | Statement |", "| --- | --- | --- | --- | --- |"]
        for k, x in enumerate(json.loads(sample.read_text()), 1):
            stmt = x["statement"].replace("|", "\\|")
            L.append(f"| {k} | {x['family']} | {x['law']} | {x['outcome']} | `{stmt}` |")
    Path(args.md).write_text("\n".join(L) + "\n")
    print("\n".join(L[:12]))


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
         "family's operations (level 2), the laws no tactic proved as equations, stated up to it (level 1),",
         "and the definitions giving isomorphisms between expressions in the family's operations",
         "(coherence data). Outcomes: `present (lemma)`; `rfl`, `derived`, `simp`: proved, no lemma states it;",
         "`open`: not proved (an agent's task, or false); `n/a`: does not elaborate for this candidate.", ""]
    show = lambda g: ("n/a" if outcome(g) == "elab_error" else
                      f"present ({short(g.get('via', '')).rsplit('.', 1)[-1]})" if outcome(g) == "present"
                      else outcome(g)) if g else ""
    none = []
    for p in plan:
        same, coh = p.get("sameness", []), p.get("coherence", [])
        if not same and not coh:
            none.append(short(p["family"]))
            continue
        got = res.get(p["slug"], {})
        L += [f"## {short(p['family'])}", ""]
        if same:
            props = ["refl", "symm", "trans", "comp", "map", "comap"]
            L += ["| Sameness | Kind | " + " | ".join(props) + " |", "|" + " --- |" * (len(props) + 2)]
            for kind, decl in same:
                label = decl.rsplit(".", 1)[-1]
                cells = []
                for pr in props:
                    g = got.get(f"{label}:{pr}")
                    if kind == "setoid" and pr in ("refl", "symm", "trans"):
                        cells.append("by construction")
                    elif kind == "type" and pr in ("refl", "symm", "trans"):
                        cells.append(f"`{label}.{pr}`" if f"{decl}.{pr}" in names else ("none" if names else ""))
                    else:
                        cells.append(show(g) if g else "")
                L.append(f"| `{short(decl)}` | {kind} | " + " | ".join(cells) + " |")
            ups = [(l["law"], got.get(l["law"])) for l in p["laws"] if l["template"] == "up to"]
            ups = [(n, g) for n, g in ups if g and outcome(g) != "elab_error"]
            if ups:
                L += ["", "Up to it: " + "; ".join(f"`{n}` {show(g)}" for n, g in ups) + "."]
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
    g.add_argument("--only", help="the results.json of an earlier run: keep only its laws whose outcome is in --status")
    g.add_argument("--status", default="open")
    g.add_argument("--upto", action="store_true",
                   help="instead of the laws, write them up to each sameness found (level 1) and whether each "
                        "sameness is a congruence (level 2); with --only, for the laws that outcome selects")
    r = sub.add_parser("run")
    r.add_argument("--project", required=True)
    r.add_argument("--work", required=True)
    r.add_argument("--jobs", type=int, default=2)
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
