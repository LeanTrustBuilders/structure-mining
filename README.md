# structure-mining

Families of definitions in a Lean library often carry a known mathematical structure: a category, a
groupoid, a monoidal or copy-discard category, a pair `map`/`comap`, a closure operator. A structure
is a short specification (a few operations, a few equations) with a body of theory about every model
of it. Once a family is recognized as a model, the specification is a checklist for its API, and
the theory is a source of lemmas and definitions.

This repository holds the first step: `structure_probes.py` reads a dataset written by
[trust-extract](https://github.com/LeanTrustBuilders/extractor) and lists the families of a library,
the structure each seems to carry, and the gaps in their API. It needs no Lean and no agent.

## The method

1. **Inventory.** The families of objects and morphisms and the operations they already have, read
   from the types of the declarations: bundled morphism types (`comp`, `id`), predicates on
   functions closed under composition (`Measurable`), type formers (`map`, `pure`, `bind`), lattices
   of substructures with `map` and `comap`, restriction systems (`restrict`, "locally").
2. **Recognition.** Each family is matched against a catalogue of structures, with a dictionary from
   structural roles (composition, tensor, copy, …) to the library's declarations.
3. **Test.** Each axiom is stated in the family's own vocabulary. It is present (an existing lemma
   closes it), missing (provable: a lemma to add), false (a counterexample, and the hypothesis that
   restores it), or undecided.
4. **Extraction.** Missing lemmas; simp sets oriented by the structure's coherence theorem; lemmas
   for the maps between two families; missing definitions (deterministic morphisms, marginals);
   theorems transferred from the abstract theory; parallel APIs unified; generalizations.
5. **Triage.** Ranking by gaps, by how much the library uses the family, and by how much its proofs
   reach into the definitions of its operations. A missing law is worth adding when existing proofs
   would use it: those that re-derive it in place (its consumers), or the roadmap step that needs it.

Detection runs in tiers, each cheaper than the next: scripts over the dataset (tier 0, this
repository), a metaprogram pass (tier 1), axiom statements tried with `rfl`, `simp` and `exact?`
(tier 2), and agents for the top candidates only (tier 3).

The same catalogue can serve when code is written. A roadmap declares the structure a family
carries, a worker instantiates a standard API file for that structure, and the same file is the
checklist of an audit.

| Structure | Checklist | Example families |
| --- | --- | --- |
| category, groupoid | associativity, units; inverses | bundled morphism types, equivalences |
| symmetric monoidal | functoriality of ⊗, naturality, pentagon, hexagons (Mac Lane coherence) | kernels with `∥ₖ`, linear maps with `TensorProduct.map` |
| cartesian | `fst ∘ ⟨f, g⟩ = f`, uniqueness of pairing | `Measurable`, `Continuous` |
| copy-discard, Markov | comonoid laws, compatibility with ⊗; discard natural | s-finite and Markov kernels |
| additive with biproducts | bilinear composition, biproduct equations | linear maps, matrices |
| dagger | involutive, reverses composition | matrices with `conjTranspose`, isogenies with their dual |
| monad | monad laws, strength, commutativity (Fubini) | `Measure`, `PMF`, `Filter` |
| Galois connection, indexed poset | `l a ≤ b ↔ a ≤ u b`; functoriality, Frobenius, Beck–Chevalley | `map` and `comap` of sets, filters, submodules, σ-algebras |
| site and sheaf, nucleus | restriction, covers, gluing; inflationary, idempotent, meet-preserving | stopping times with localizing sequences, "locally" |

## API templates

`templates/StructureTemplates/` holds one Lean file per structure, for writing a family's API by
instantiating it rather than inventing it:

| Template | Blocks | Laws | Derived | Mathlib instantiation (`templates/Examples/`) |
| --- | --- | --- | --- | --- |
| `Category` | category, groupoid, duality, preadditive | 9 | 58 theorems, 9 definitions | `EquivGroupoid`: `Equiv` |
| `Action` | `map` and `comap` along morphisms, Galois connection, Frobenius | 6 | 28 theorems, 1 definition | |
| `Products` | products, coproducts on the same objects, biproducts | 18 | 38 theorems, 7 definitions | |
| `Sameness` | morphisms, inverses and an action up to a sameness | 18 | 25 theorems, 13 definitions | |
| `Monoidal` | monoidal, symmetric, a distributor between two monoidal structures | 26 | 51 theorems, 5 definitions | `EquivProdSum`: `Equiv` with `prodCongr`, `sumCongr`, `prodSumDistrib` |
| `CopyDiscard` | copy-discard, Markov | 27 | 43 theorems, 10 definitions | `MarkovKernels`: Mathlib's `Stoch` |
| `Closed` | tensor of morphisms, currying | 9 | 24 theorems, 7 definitions | `LinearMapClosed`: `TensorProduct.curry` and `lift` on `ModuleCat ℚ` |
| `Monad` | monad and Kleisli category, `map`, `join`, commutative | 6 | 26 theorems, 5 definitions | `PMFMonad`: `PMF` |
| `Functor` | functor, faithful, groupoid, duality | 16 | 17 theorems, 3 definitions | `KernelDeterministic`: `Kernel.deterministic` on `MeasCat` |
| `Universal` | free object (`of`, `lift`), quotient or localization | 14 | 22 theorems, 9 definitions | `FreeGroupUniversal`: `FreeGroup`, `G ⧸ K` |
| `Graded` | grading by a monoid, order, best grade | 8 | 26 theorems, 7 definitions | `LipschitzGraded`: `LipschitzWith`; `OpNormGraded`: `‖f‖₊` |
| `Pairing` | dagger, pairing, nondegeneracy, adjoints, symmetry, alternation | 17 | 82 theorems, 14 definitions | `InnerProductAdjoint`: `LinearMap.adjoint` |
| `Graphoid` | symmetry and decomposition, triviality, weak union and contraction, intersection | 6 | 17 theorems | `CondIndepGraphoid`: `CondIndep`, the first two blocks |
| `Sheaf` | action of a meet-semilattice, covers, separation, gluing, transitivity | 7 | 37 theorems, 9 definitions | `MeasurableCoverSheaf`: indicators and countable measurable covers |
| `Nucleus` | inflationary and monotone, meets, stability, idempotence | 6 | 27 theorems, 5 definitions | `ProbabilityLocally`: `ProbabilityTheory.Locally` |
| `Germ` | action, a filter stable under pullback, transitivity | 4 | 42 theorems, 12 definitions | `IndicatorGerm`: indicators along `l.smallSets`, whose germs are `Filter.Germ` |

Each file has three kinds of blocks:

- **Signature**: the family's types and operations, as `axiom`s behind local notations (`Homₜ X Y`,
  `g ⊚ f`, `𝟙ₜ X`, `f⁻¹ₜ`, `mapₜ f a`, `liftₜ f g`, `a ≋ₜ b`, …);
- **Axioms**: the laws the family proves, as `axiom`s;
- **Derived**: definitions and theorems whose proofs use only the axioms.

To instantiate a template, copy it next to the family, point the notations at the family's
operations (a notation also absorbs argument order: `g ⊚ f` can be `f.trans g`), replace each axiom
by a theorem of the family with the same name and binders, and rename to the family's conventions.
The derived proofs use only the axioms, and pass arguments to them by name, so they compile with
few changes. Each file's docstring says how to adapt it: it is a starting point, not a
specification, and its universes, hypotheses and entries are the family's to change. Its advice
comes from instantiating the templates for five Tau Ceti families: declare variables before the
notations that name them; use what the family already has (a Mathlib category, its own notion of
isomorphism) instead of the template's `Mono`, `Epi`, `IsIso`; state on the nose what holds on the
nose; prove a sameness defined by an invariant through that invariant; let `map` and `comap` act
along different morphisms when they do.
The examples do it for a Mathlib case each: the signature points at Mathlib's definitions, the axioms
are theorems proved from Mathlib's lemmas, and the derived part follows, verbatim or nearly. They
check that the axioms are the right ones: `toMonoidalCategory`, `toCopyDiscardCategory`,
`toMarkovCategory`, `toFunctor`, `toAdjunction`, `toNucleus` build Mathlib's structures from them,
and `IndicatorGerm` proves the template's germs to be `Filter.Germ`. They also found what Mathlib
lacks: `PMF.join`; `Filter`'s `bind_pure` and `bind_bind` outside its `LawfulMonad` instance;
`Kernel.deterministic_id`; weak union, contraction and the σ-algebra form of triviality for
`CondIndep`; a least Lipschitz constant. In a `variable` line, a local notation that names a section
variable elaborates to `sorry` with no error there: instantiations write such types out.

The templates build against the Mathlib of Tau Ceti `7a603b6` (`lakefile.toml`); CI builds them and
the examples. The laws of tier 2 are the axioms of these templates; it states a law for a family
only where it can point the law's notations at the family's operations, so for now the laws of the
templates `Category`, `Action`, `Products` and `Sameness`. An API entry is stated with the axioms
of its own template.

## Use

```
python3 -I structure_probes.py --dataset DIR --out report.json --md report.md
python3 -I structure_probes.py --dataset DIR --sites Some.definition   # its inline uses, by lemma
python3 -I structure_probes.py --dataset DIR --consumers Some.Family report.json   # who needs its laws
python3 -I structure_probes.py --check benchmark/mathlib-cases.json report.json   # known cases found?
python3 -I structure_probes.py --self-test
```

Requires numpy and scipy (`requirements.txt`). `--scope all` includes upstream declarations, `--top N`
sets the rows per summary section, and `--help` lists the thresholds of the parallel and leak probes.

A dataset comes from the extractor (`lake env trust-extract extract --root <Prefix>`), or from a
published one: Tau Ceti's review site publishes one several times a day, as the releases
`dataset-<sha12>` of
[TauCetiReviewSite](https://github.com/TauCetiProject/TauCetiReviewSite/releases).

## Probes

| Probe | Data | What it flags |
| --- | --- | --- |
| `names` | declaration names | namespaces whose definitions match a name signature (`comp`/`id`, `refl`/`symm`/`trans`, `map`/`comap`, `prodCongr`/`prodComm`/`prodAssoc`, `pure`/`bind`), with the conventional law names absent |
| `shapes` | statement or signature facet | definitions classified by the shape of their type (comp, id, tensor, swap, associator, unitor, copy, discard, projection, pairing, inverse, for × and ⊕; map, comap; a function as a morphism, `Kernel.deterministic`; a monad's unit, `bind` and `join`, `Measure.dirac`, `Measure.bind`, `Measure.join`; a restriction along an order, `restrict (x : F U) (h : V ≤ U) : F V`, as a `comap` along `≤`: a presheaf on a poset), grouped by the head constant of the morphism type, or of the type constructor for a monad |
| `interactions` | statement edges | pairs of operations the structure requires to interact (projection and pairing, swap and tensor, map and the composition of the acting morphisms, …) with no theorem mentioning both |
| `instances` | statement and term edges | abstract classes already instantiated with a family's operations (`Category`, `Functor`, `GaloisConnection`, `Nucleus`, …) |
| `leak` | term edges | theorems about a family whose proofs use constants of the operations' definitions that their statements do not mention |
| `inline` | term and statement edges | proofs that unfold a definition (through `foo_def` or `foo_eq`, or, for a family's operations, definitionally) to use a lemma about what it is built from: the lemmas the definition lacks, by the number of proofs that re-derive them. `--sites foo` lists those proofs: what a refactor that adds the lemmas rewrites |
| `consumers` | term and statement edges, `roadmap` and `source` facets | for each interaction gap, the declarations whose term (proofs included) uses both operations, so handles their interaction with no law to cite. Strong sites re-derive the law in place: through the family's extensionality (`ext`, `…_injective`), or through the law one level down, a lemma relating what the two operations are built from and shaped like a law (`dgComp_dgId` after unfolding `dgCompZero_def`; a lemma that names other morphisms, `dgComp_coneRotateHom_coneRotateInv`, says that two given morphisms are inverse and does not count). Inherited sites have that evidence in the body of a definition they use as well (they re-derive the law next to it, or `dsimp` copies its proof into their statement: the source tells); weak sites only mention both operations (a functor's `map_id` and `map_comp`). With the roadmap of each site. `--consumers Family report.json` lists the sites with the lemmas that are the evidence |
| `patterns` | statement or signature facet, lemma names | structures that one definition's type shows, with the laws its lemmas' names state: an action (`op m (op n x) = op (m * n) x` as `op_op`: `stoppedProcess`, `Set.indicator`, `Measure.restrict`), a predicate graded by a constant (`LipschitzWith K f`), a map between two families of morphisms (a functor: `Kernel.deterministic`), a `lift` out of a free object or quotient (`FreeGroup.lift`, `MvPolynomial.aeval`), currying (`TensorProduct.curry`), a filter and its transitivity (`nhds`, `eventually_eventually_nhds`), a pairing (`dotProduct`), a ternary relation named like an independence (`CondIndep`) |
| `operators` | statement facet and edges | closure-like endomaps on sets or predicates (`locally`, `localization`, `closure`, …), possibly curried (`Locally p 𝓕 X P` is a predicate on `X`), and which laws of a nucleus theorems state: monotone, inflationary, idempotent, preserving meets. A nucleus is a topology on the predicates, whose fixed points are the sheaves |
| `gluing` | statement or signature facet | for the restrictions along an order: theorems with a hypothesis about the restrictions of an element to every piece of a cover (`∀ i, P (x.restrict ⋯)`, with `⨆ i, U i = U`) and a conclusion about the element itself, `P x` or `x = y` (locality) or `∃ x, …` (gluing). Along an order, statements print proofs as `⋯`, so the functoriality of a restriction is found by lemma names (`restrict_restrict`, `restrict_trans`; `restrict_self`, `restrict_refl`) |
| `parallel` | declaration names, meaning hashes | namespaces with similar name sets, the names most neighbours have and one lacks; equal statements under different names |
| `docstrings` | docstring facet | structural keywords by namespace |
| `ranking` | all | `(2·interaction gaps + 2·[category without instance] + ½·min(5, absent law names) + ½·min(5, parallel gaps)) · log₂(2 + users) · (1 + leak)` |

Without the statement facet, the shape probes read the `signature` facet (`Name.{u} (x : α) … : β`,
with the constants it names) and guess binder roles from the brackets. With neither, only `names`,
`instances`, `parallel` and `docstrings` run. Facets are streamed, and only the rows of definitions
and instances are kept. An endomorphism counts as an identity only if its name says so (`id`, `refl`,
…), and a map `α → M α` as a monad's unit only if its name says so (`pure`, `dirac`, `singleton`,
`of`, …: `Set.Ici` and `nhds` have the shape too). The ranking keeps the families whose type is the
project's own.

## Results on Tau Ceti

[`results/tauceti-7a603b6.md`](results/tauceti-7a603b6.md) is the report on Tau Ceti `7a603b6`
(1,159,860 declarations, from TauCetiReviewSite's dataset, signature fallback; 1.5 minutes, 6.4 GB).

| Surfaced | Count |
| --- | --- |
| families recognized by shape | 524, 401 of them keyed by a Tau Ceti type |
| Tau Ceti families with a pair of operations no lemma relates | 128 (251 pairs: 161 `map`/`comap` functoriality along morphisms, 34 along an order (restrictions), 45 groupoid laws, 9 monoidal, products, copy; `HolderSpace.const` and `map`; `SmoothEmbedding.ofIsSmoothEmbedding` and the identity) |
| families with composition and identity but no `Category`-style instance | 57 of 87 |
| equal statements under different names | 338 groups, 828 declarations |
| ranked candidates | 710, 46 of them scoring at least 20 |

Checked against the dataset:

- `Isogeny` has `comp`, `id` and `dual`, with `comp_assoc`, `id_comp`, `comp_id`, `dual_comp`,
  `dual_dual` and `comp_dual`: a category with an involutive duality that reverses composition.
  357 statements use these operations, and there is no `Category` instance and no `dual_id`.
- `Comodule.Hom` has `prodLift`, `prodFst`, `prodSnd`, `prodInl`, `prodInr` and `prodDesc` with only
  their `_apply` and `_toLinearMap` lemmas: none of the biproduct equations.
- `Diffeology.DSmoothEquiv` has the groupoid laws, and `prodCongr`, `prodComm`, `prodAssoc` with no
  lemma relating them to each other or to `trans` and `refl`.
- `GradedExactEquiv`, `LinearHomotopyEquiv` and similar families have `refl`, `symm` and `trans` and
  no groupoid laws. Their laws likely hold only up to isomorphism or homotopy, so the equalities may
  be false: the structure to match is a bicategory. This is the "false" outcome of the test step.
- Equal statements: `Fact (0 < 2π)`, `Fact (Nat.Prime 7)` and `finiteDimensional_of_finrank_eq_four`
  are each proved in four namespaces.
- Inline uses: 2,722 definitions have at least two proofs that unfold them to use a lemma about
  what they are built from; 66 are operations of a family. Among those, `dgCompZero` (composition
  of DG morphisms of degree 0, defined as `dgComp f g (zero_add 0)`) leads: 54 declarations in 25
  modules unfold `dgCompZero_def` to use `dgComp_dgId` (7), `dgComp_zero` (7), `dgId_dgComp` (3),
  `dgComp_assoc` (3) and homotopy-category lemmas about `dgComp` (12). These are the unit, zero and
  associativity laws that tier 2 finds stated by no lemma. Outside the families,
  `ParabolicC2HolderSpace.timeExtension` is unfolded at 77 sites in 31 modules to reach
  `hasSpatialFDerivAt` and the `slabMk` lemmas, and `GroupPresentation.relators` at 59 to reach
  `Relator.toWord_mul`, `_gen` and `_pow`. In the definitional channel, casts (`Cell.cast_heq`) and
  extensionality lemmas (`StrictDoubleFunctor.hext`) also show up. A lemma that discharges a
  hypothesis of the definition's own API (`Measurable.aemeasurable` next to
  `map_apply_of_aemeasurable`) does not count.
- Consumers: of the 136 ranked families with interaction gaps, 41 have declarations whose term
  uses both operations of a gap, and 10 have strong sites: 16 declarations, with 6 inherited and
  146 weak. For the other 95, no declaration of the library combines the two operations, so a law
  relating them would have no proof to serve. Read in the sources, 10 of the 16 strong sites
  re-derive the law in place, 4 do so in part, and 2 prove that a given composite is an identity
  (`DGFunctor.isoOfComponents`). They are `dgCompZero`'s unit laws, through `dgComp_dgId` and
  `dgId_dgComp` after unfolding `dgCompZero_def` (`homMk_edgeMk_eq_of_homOf_eq` and
  `leftMappingSpaceEdge` in the roadmap EnhancedDerivedSheaves, the category instance of the homotopy
  category and `isTriangulated` in DGAInfinity); the category instances of `PrelaxTightTrans`,
  `LaxTightTrans`, `OplaxTightTrans` and `PointRepresentationCat.Hom`, whose unit laws are proved by
  extensionality in the instance and stated nowhere else; `rigidifiedIso_eq_of_autSubgroup_eq_bot`
  (JacobianChallenge), which proves an equation of `RigidifiedIso`s built with `trans` and `symm` by
  extensionality; and `orderIdealCongr`, which proves that `comap` undoes `map`. Checked against
  the first Tau Ceti PRs of this method: the unit-law sites that #63855 rewrote are two strong sites
  and one inherited (`leftMappingSpaceEdge_edge_coe`; the fourth site it rewrote uses a zero law,
  which the catalogue does not have); the one site that #63937 rewrote is `RigidifiedIso`'s only
  strong site; `GradedPairEquiv` and `StarHomotopyEquiv`, whose PRs (#63924, #63941) were closed
  because no proof used their laws, have none. Of the top 20 families of the ranking, only
  `HolderSpace` has a strong site: the ranking measures gaps and users, not consumers.
- Sheaves: none found. 28 definitions restrict along an order, 10 of them with both functoriality
  lemmas (`ContMDiffAlmostComplexStructure.ofLE_ofLE` and `ofLE_refl`); most `ofLE` restrict the
  smoothness degree (`m ≤ n` in `ℕ∞`), not an open set. No theorem about them quantifies over the
  pieces of a cover (244 read). Of the closure-like operators, `closureOnCompacts` states the four
  nucleus laws, and `LocallyAnalytic` (a predicate, as `ProbabilityTheory.Locally` is) states
  monotonicity and meets only.

A survey of one cluster, the homotopy notions of Tau Ceti, against a standard API taken from Mathlib's
names: [`results/homotopy-cluster-tauceti-7a603b6.md`](results/homotopy-cluster-tauceti-7a603b6.md).

## Detection benchmark

`benchmark/mathlib-cases.json` lists, for each structure of the catalogue, Mathlib families known to
carry it: kernels (category, symmetric monoidal, copy-discard), equivalences (groupoid, × and ⊕),
linear maps (biproducts), `Matrix.conjTranspose` (dagger), the Giry monad, `PMF` and `Filter` (monad),
`Submodule` and `Set` (map and comap), `stoppedProcess` and `Set.indicator` (actions), `LipschitzWith`
(graded), `Kernel.deterministic` (functor), `FreeGroup.lift` and `MvPolynomial.aeval` (universal
property), `TensorProduct.curry` (closed), `dotProduct` (pairing), `nhds` and `ae` (filters),
`ProbabilityTheory.Locally` (nucleus), `FamilyOfElements.restrict` (restriction), `CondIndep`
(graphoid). `--check` reads a report and says which it finds:
[`results/benchmark-mathlib-0c200c9.md`](results/benchmark-mathlib-0c200c9.md). On Mathlib `0c200c9`
all 32 tier 0 cases are found; the category up to a sameness is left to tier 2. The benchmark
measures recall on known cases, not precision: on Tau Ceti the `functor` pattern lists 540
definitions and the `action` pattern lets involutions (`conj_conj`) through.

## Results on Mathlib

[`results/mathlib-0c200c9.md`](results/mathlib-0c200c9.md) is the report on Mathlib `0c200c9`
(333,301 declarations, from `mathlib-datasets`, with the statement facet; 20 s, 1.4 GB). It checks
what the probes see where the structure is known:

- `ProbabilityTheory.Kernel` (rank 32 of 953): composition, identity, copy, discard, swap, tensor and
  pairing; `map` and `comap` along functions; `deterministic`, a function as a kernel; and the
  `CopyDiscardCategory` instance on `SFinKer` (`instances`). Not seen: the associator and unitors,
  written as `deterministic` of measurable equivalences, and the conditions (`IsMarkovKernel`,
  `IsSFiniteKernel`) under which the laws hold.
- `MeasureTheory.Measure`: the Giry monad, with `dirac`, `bind`, `join` and `map`, and theorems relating
  each of the six pairs (unit and `bind`: 4; `bind` and `map`: 15; …).
- Inline uses: 200 definitions, far fewer and smaller than in Tau Ceti; the largest is
  `Module.Basis.span`, unfolded at 30 sites to use `Basis.coe_mk`, `Submodule.map_top` and
  `Submodule.map_span`.
- Consumers: of 266 ranked families with interaction gaps, 113 have declarations whose term uses
  both operations of a gap, 21 have strong sites (38 declarations, 1 inherited, 639 weak). Most strong
  sites are instances whose fields prove the laws for the family's own operations by
  extensionality: `Functor.category` and the category instances of modifications of lax and oplax
  transformations, the commutative group structures of `ContinuousMonoidHom` (pairing with
  composition), and for kernels `SFinKer.instCopyDiscardCategory` and `SFinKer.instComonObj`, which
  re-derive the copy–discard laws of `Kernel` from the `deterministic` lemmas. The 4 sites of
  `FormalMultilinearSeries` (`hasFPowerSeriesAt_log_one`, …) prove power series equal by
  extensionality and mention `map` and `comap` in passing: noise.
- Sheaves: `ProbabilityTheory.Locally`, localization by stopping times, is found as an operator on
  predicates on processes with all four nucleus laws stated (`Locally.mono`, `Locally.of_prop`,
  `IsStable.locally_locally_iff`, `IsStable.locally_and_iff`): a topology, whose fixed points, the
  properties that hold locally exactly when they hold, are its sheaves. `RingHom.Locally` states
  inflation and idempotence, not monotonicity or meets; `sheafify` idempotence. Of 15 restrictions along
  an order (`Presieve.FamilyOfElements.restrict`, `ModularForm.restrict`, …) only
  `SimpleGraph.ComponentCompl.hom` states both functoriality lemmas, and none has a locality or gluing
  theorem of this form: Mathlib states its sheaf conditions through `IsSheafFor` and functors on
  `Opens`, which `instances` sees.
- New gaps of the monad roles: `ProbabilityMeasure` (`diracProba` and `map`), `Filter` (`join` with
  `bind` and with `map`), `Multiset` (`bind` and `join`), `Computation` (`join` with `pure`, `bind`
  and `map`). Monads whose lemmas use the class's `pure` and `>>=` (`Trunc`, `PLift`, `Semiquot`) show
  gaps that are not.

## Tier 2: the laws, checked by Lean

`tier2/tier2.py` checks the laws of the API templates on the top families of the ranking, in a built
checkout of the project. The laws are the templates' axioms, read from the Lean files: each axiom
becomes a law, its variables named holes and its hypotheses premises. For a family, the generator
points the templates' notations (`⊚`, `𝟙ₜ`, `⁻¹ₜ`, `mapₜ`, `liftₜ`, …) at the family's operations, in
one section per context, and states every law whose notations the section defines. The contexts
are the family's own morphisms, and its action: one section when `map` and `comap` act along the
same morphisms, one each when they do not (an extension is pushed out along module morphisms and
pulled back along group morphisms), and then no law uses both. The notations take their arguments
syntactically (`𝟙ₜ X` puts `X` into the identity's application): a function `fun X => Hom.id X`
would need instances on a bound `X`.

The morphism section also points the notations of `Monoidal` and `CopyDiscard` at the roles tier 0
gives: `⊗ₘₜ` (`tensor×`), `⊕ₘₜ` (`tensor⊕`), `βₜ` (`swap×`), `αₜ`, `λₜ`, `ρₜ` and their inverses
(`associator×` and `unitor×`, sorted by their types; an inverse the family lacks is its inverse of
the map), `Δₜ` (`copy`), `εₜ` (`discard`), with `⊗ₒₜ` the product of types. A type constructor with
a unit, `bind`, `map` along functions or `join` gets a section with the laws of `Monad`.

With `--patterns REPORT.json` (a tier 0 report), each candidate of tier 0's patterns is tested
against its template: a graded predicate against `Graded`, a pairing against `Pairing`, a map
between two families against `Functor`, an action against the action block of `Sheaf`, currying
against `Closed` (the candidates with a law that no lemma names first, by importance, and a few with
all their laws named, as controls). A candidate's other arguments become named holes shared by the
whole statement (`?h_stochasticForm_0` is the form `A` of `stochasticForm A X Y`), so its notations
are expanded in the statements: the right side of a notation cannot hold such a hole. An action is
applied up to its acting element, its object and the hypotheses on them (`rescale g f hf hpos`),
and no further: what follows is the action's value as a function (`Set.indicator s f x`). Variants are
stated beside the template's form: an additive grading (`K₁ + K₂`, `0`; orders of symbols add),
homogeneity with `•`, the meet the other way round, and the actions of monoids (`*` or `+`, `1` or
`0`). `--exclude-plan PLAN.json` leaves out the laws an earlier plan has, to run only new ones, and
`--families` names the families to test instead of the top of the ranking.

```
python3 -I tier2/tier2.py generate --dataset DIR --probes report.json --out WORK --top 40 --kinds axiom
python3 -I tier2/tier2.py run --project CHECKOUT --work WORK --jobs 1
# the API entries, where the axioms of their block hold (see below), added to the run
python3 -I tier2/tier2.py generate --dataset DIR --probes report.json --out ENTRIES --kinds entry \
    --after WORK/results.json
python3 -I tier2/tier2.py run --project CHECKOUT --work ENTRIES --jobs 1
python3 -I tier2/tier2.py merge --base WORK --update ENTRIES
python3 -I tier2/tier2.py report --work WORK --probes report.json --md tier2.md
```

A law reads `(?h ⊚ ?g) ⊚ ?f = ?h ⊚ ?g ⊚ ?f` under the family's notations. The checker
(`tier2/Checker.lean`, a `#law` command) elaborates it, closes it over whatever unification leaves
unknown (variables, objects, the types they live in, instances), so no context has to be written
by hand, and tries `exact?`. Then it applies the lemmas tier 0 found by name for the law
(`#law … using [stochasticForm_add_left]`), in both orientations: one that closes the goal states
the law up to unfolding, which `exact?` does not try (`rescale_rescale` multiplies pointwise,
`fun b ↦ h b * f b`, where the law has `h * f`). Then `rfl`, `simp`, `ext <;> simp` and `simp` then
`abel` (when the imports provide `abel`), under a heartbeat budget. When none
proves it, it unfolds the family's own operations, one at a time and then all together, and tries
`simp`, `exact?` and `ext <;> simp` again: a lemma may exist only for what an operation is defined
as (`dgCompZero f g := dgComp f g (zero_add 0)` has no unit lemma, `dgComp` has one). Last, a named
lemma that `apply` left hypotheses for gives `conditional`, a law the family states under conditions
(`stochasticForm A` is additive when `A` is measurable and bounded) that the template does not
know. Before all this, each instance the closed statement takes is synthesized again from the
binders before it: an instance postponed while the types were unknown (`•` on `Lp U 2 P`) would
otherwise be an arbitrary one, and the law false. An error that elaboration logs rather than
throws (a numeral `0` whose `OfNat` instance fails) makes the law `elab_error`: closing over the
failed instance would state another law. One family is checked per `lake env lean` process
(up to 10 GB with 60 imports). A law is stated over the weakest instances its operations need, which
can be too weak for it to hold: `dotProduct` needs `Mul` and `AddCommMonoid`, and its additivity, over
those alone, is false (`add_dotProduct` asks for a semiring), so the law stays open.

The report also says what a family may already have, which an agent should use rather than
rebuild: the families named inside it or around it (`Isogeny.Hom` next to `Isogeny`), and the
theorems stating its composition or identity together with the morphisms of a Mathlib category
(`ComoduleCat.ofHom_comp`, `dgClosedHom_comp`).

On Tau Ceti `7a603b6`, the top 40 families gave 197 laws of the four first templates
([`results/tier2-tauceti-7a603b6.md`](results/tier2-tauceti-7a603b6.md)). The laws of the
preadditive and biproduct blocks are stated only for the 4 families with an additive instance on
their morphisms; elsewhere a `+` would elaborate with the missing instance closed over.

| Outcome | Laws |
| --- | --- |
| a lemma states it | 34 |
| no lemma; `exact?` proves it from an extensionality lemma or by unfolding | 60 |
| no lemma; `ext <;> simp` proves it | 14 |
| no lemma; `rfl` proves it | 8 |
| no lemma; `simp` proves it once an operation is unfolded | 4 |
| no lemma; `simp` then `abel` proves it | 1 |
| not proved by these tactics | 58 |
| does not apply (no order on the family, or a binder the generator got wrong) | 18 |

So 87 laws that no lemma states are proved, in 27 of the 40 families: among them the unit and zero
laws of `dgCompZero`, associativity of linear homotopy equivalences (which `ext <;> simp` leaves at
`add_assoc`), and the product and biproduct laws of comodule morphisms. Of the 87 tier 0 gaps these
templates test, 86 have a law that no lemma states.

Before the laws came from the templates, a table in `tier2.py` stated 220 laws; of the 135 laws
both versions state, 128 have the same outcome, 6 more are proved by `rfl`, and one more is proved
(that associativity, by the `abel` step).

Most of the 58 laws not proved are false as equalities and hold up to isomorphism: the groupoid
laws of equivalences of categories (`GradedExactEquiv`, `ExactEquiv`) and of homotopy equivalences,
composition of cospans (by pushouts), and `comap id = X` for group extensions whose `comap` builds a
new twisted product. Some are true and beyond the tactics: associativity of `dgCompZero`, whose proof
needs the degree equations of `dgComp_assoc`, and the extensionality laws of comodule morphisms
(`hom_ext`, `hom_ext'`) and their biproduct identity, which the pilot proved in a few lines each.
For the families of the first kind the template to match is `Sameness`, or a bicategory.

With the notations of `Monoidal`, two of the 40 families gain 10 laws, all of which hold.
`Diffeology.DSmoothEquiv` is a symmetric monoidal category under products: pentagon, hexagon,
symmetry and the functoriality of `prodCongr` hold, and only the inverse laws of `prodAssoc` are
stated as lemmas. Tested with these laws, all 92 tier 0 gaps the templates reach are confirmed (19
are not reached). Running the 197 laws again with the checker's new steps (instances synthesized
again, `using`) changes none of their outcomes.

### API entries

The templates' derived theorems whose statements use only the notations (`inv_inv`, `dual_id`,
`map_comp'`, `lift_comp`; not those about the template's own definitions, such as `Mono` or
`prodMap`) are the API an instance gets for free. `generate --kinds entry --after RESULTS` states
them as entries, for each family and block where all the axioms of the block hold in the earlier
run: the entries follow from the axioms, so `inv_comp_cancel_left` is not asked of a dual that is
not an inverse, nor `map_mono` of fibres with no order. The question for an entry is only whether a
lemma states it, so the checker does not unfold there, and every outcome but `present` means the
library lacks it. `merge` adds the entries to the run, and `report` counts them apart.

On Tau Ceti `7a603b6`, 273 entries apply in 29 of the 40 families (10 minutes). 34 are stated by a
lemma. 88 are proved by a tactic but stated by none, and 151 need the template's proof from the
axioms (`cancel_left`, `inv_eq_of_comp_eq_id`, `map_injective_of_retraction`). `Isogeny` states
none of its 8 (`dual_id`, `dual_inj`, `dual_eq_iff_eq_dual`, …); `Diffeology.DSmoothEquiv` states 4
of 22 (`symm_symm`, `symm_refl`, `symm_trans`), and lacks the cancellation lemmas. The functoriality
of `map` and `comap` as equations of functions (`map_comp'`, `comap_comp'`) is stated once in 30
checks, though `rfl`, `ext <;> simp` or an extensionality lemma proves 22 of them. With the
entries, all 87 tier 0 gaps that the templates test are confirmed.

Tier 2 ran on the ranking before the monad roles of tier 0, which moved `HolderSpace` (a `const`
with no lemma relating it to `map`) into the top 40 and `FactorSet` out of it.

### The patterns of tier 0

With `--patterns`, 79 candidates of tier 0's patterns were tested (about 50 minutes): for each
pattern, up to 20 with a law no lemma names and 3 controls. The core law of the pattern says
whether a candidate is one:

| Pattern | Candidates | Core law holds | Examples |
| --- | --- | --- | --- |
| pairing | 23 | 10 | `stochasticForm` (additive when `A` is measurable and bounded: `conditional`), `l2Pairing`, crossing forms |
| action | 23 | 9 | `MonoidHom.scalarTwist`, `Representation.charTwist`, `ContMDiffRiemannianMetric.rescale` (monoids), `InternalGrading.shift` (additive), `SimplicialComplex.restrict` (the meet the other way round) |
| functor | 23 | 3 | `Isogeny.Hom.ofIsogeny`, `PseudoDoubleFunctor.toLax`, `toOplax` |
| curry | 2 | 2 | `DSmoothMap.curry`, `ZeroAtInftyContinuousMap.curry` |
| graded | 8 | 1 | `IsPIndependent` (under hypotheses) |

The rest is mostly tier 0's noise (definitions with the shape and not the structure: a functor
pattern catches many maps between unrelated families, and the pairing hint takes the weights `a b`
of `WeightedPlane.symplecticForm a b` for its arguments), some laws that need hypotheses tier 0
found no lemma for, and some that do not elaborate. 12 laws of the candidates are proved and stated
by no lemma, in 8 candidates: the crossing forms (`ContinuousLinearMap.crossingForm`,
`Matrix.crossingForm`, `lagrangianCrossingForm`) are additive in their second argument with no
lemma saying so, and two of them vanish on the diagonal by `ext <;> simp`. `rescale` states its laws
pointwise (`rescale_rescale` has `fun b ↦ h b * f b`), which only the `apply` step sees.

### Known cases in Mathlib

The same checks on Mathlib `0c200c9`, for the families of the detection benchmark and one known
case of each pattern ([`results/tier2-mathlib-0c200c9.md`](results/tier2-mathlib-0c200c9.md)),
find the structures as lemmas:

| Structure | Laws stated as lemmas |
| --- | --- |
| Category, symmetric monoidal (kernels) | `comp_assoc`, `swap_parallelComp`, `swap_swap`, `swap_copy` |
| Symmetric monoidal groupoid (`Equiv`) | `trans_assoc`, `prodCongr_trans_prodCongr`, `prodComm_trans_prodComm`, `sumCongr_trans` |
| Monad (`PMF`) | `pure_bind`, `bind_pure`, `bind_bind`, `map_comp` |
| Biproducts (linear maps) | `fst_comp_prod`, `coprod_inl`, `fst_comp_inl`, … |
| Action | `indicator_indicator`, `stoppedProcess_stoppedProcess`, `mulShift_mulShift`; `restrict_restrict` (`conditional`: `MeasurableSet`) |
| Functor | `Kernel.deterministic_comp_deterministic` (stated the other way round) |
| Graded | `LipschitzWith.comp`, `.id`, `.weaken` |

They also find what Mathlib lacks. `MeasurableEquiv` and `Homeomorph` state their inverse laws but
not `trans_assoc`, `refl_trans`, `trans_refl` or the functoriality of `prodCongr`, which `Equiv` states;
`ext` proves them. `Kernel.deterministic id` is `Kernel.id` with no lemma; `TensorProduct.curry`
and `uncurry` are inverse by `TensorProduct.ext` with no lemma either. The rest stays open for
known reasons: the monad laws of `Measure` need measurability, which the template does not state;
`tensorHom_comp_tensorHom` for kernels needs s-finiteness; `dotProduct`'s additivity fails over the
weakest instances (above); and tier 0 gives `Filter.kernMap` the role of `map`.

### Up to a sameness

A law no tactic proves as an equation is often true only up to isomorphism.
`generate --upto --only RESULTS` states the laws of the template `Sameness` for the families with
unproved laws, with `≈ₜ` (on morphisms) or `≋ₜ` (on an action's fibres) pointing at each sameness
found for the family, and at `CategoryTheory.Iso`. It looks for what may say that two members of a
family are the same:

- a `Setoid` on the family;
- a `Prop`-valued relation between two members, or a type of them (used as `Nonempty (T x y)`), kept
  when it is symmetric (a `symm` or `refl` declaration) or named so (`Iso`, `Equiv`, `Concord…`, …);
- definitions in the family's namespace whose type is an isomorphism (coherence data).

The template's axioms say both things checked: the laws up to the candidate (level 1), and whether
the candidate is reflexive, symmetric, transitive and compatible with the family's composition,
`map` and `comap` (level 2); `sameness` writes the report. Proving a law up to a
sameness usually means building an equivalence, which no tactic here does: those laws are reported
for an agent, with the candidate to use.

On Tau Ceti `7a603b6`
([`results/tier2-sameness-tauceti-7a603b6.md`](results/tier2-sameness-tauceti-7a603b6.md)), 20 of the
40 families have a candidate or coherence isomorphisms. The topological and profinite group
extensions have `continuousEquivSetoid`, compatible with `map` and `comap`
(`continuousEquivSetoid_map`, `continuousEquivSetoid_comap`), so their functoriality belongs on the
quotient; `ExactEquiv` has the isomorphisms `qMapIdIso` and `qMapCompIso` of a pseudofunctor;
`GTree.SameDeformationSpace` is an equivalence and `GTree.Dominates` only a preorder. The homotopy
equivalences and `GradedExactEquiv` have none: a candidate missing definition. The cospan associator
and unitors are fields of an instance, which this detection does not see.

## Runs

| Dataset | Declarations | Time | Memory |
| --- | --- | --- | --- |
| Tau Ceti `8befae0`, with the statement facet | 97,944 | 7 s | 0.4 GB |
| Tau Ceti `8befae0`, without | 97,944 | 4 s | 0.3 GB |
| LeanMachineLearning `d707a02` | 2,753 | 0.5 s | 0.06 GB |
| Tau Ceti `7a603b6`, signature fallback | 1,159,860 | 1.6 min | 6.5 GB |
| Mathlib `0c200c9` (v4.37.0-rc2, from `mathlib-datasets`) | 333,301 | 72 s | 1.2 GB |

The `7a603b6` row predates the consumers probe (7 s of the Mathlib run) and the streamed reading of
`decls.jsonl`, which lowered the other rows' memory.

## Known noise

- Names are hints: law names differ between areas, so `names` overcounts absent laws. Interaction gaps
  come from edges and weigh more in the ranking.
- Shape classification reads pretty-printed text. Families written with an infix arrow are keyed by
  their head constant when the dataset records it, and are left out of the ranking and the leak
  probe otherwise.
- Composition and identity of morphisms written with an infix arrow (`→ₗ[R]`, `≃ₐ[R]`, …) come from a
  table in the script; an arrow missing from it shows as false `map`/`comap` gaps.
- An interaction gap can be a lemma stated through a coercion or `ext`, which the edges do not see.
- The dataset holds only the upstream declarations the project references, so an upstream instance
  can be invisible.
- The laws of a nucleus and the functoriality of a restriction along an order are found by lemma
  names (`locally_locally_iff`, `of_prop`, `restrict_restrict`), since statements print proofs as
  `⋯`: a law under another name counts as absent, and `interior`, which shrinks, passes for
  inflationary through a lemma name.

The probes read the dataset as the extractor writes it and add no facet to it.
