# The homotopy cluster in Tau Ceti `7a603b6`: a survey against a standard API

Tau Ceti defines its homotopy notions separately for each kind of object: 14 types of homotopy data,
13 homotopic relations, 6 homotopy equivalences, 7 classes of quasi-isomorphisms and weak
equivalences, and 10 homotopy categories; 9 more are left out of the check and listed at the end. None of them
duplicates another: each is for a different kind of object, and the two parallel pairs (graded and
ungraded A∞ homotopies, generalized loops absolute and relative) already have conversion maps. So
the cluster calls for a standard API copied into each notion, not for merges. Against Mathlib's
names, the homotopy equivalences and the quasi-isomorphism classes are already close to standard;
the homotopy data lack most of the relation layer; and three gaps are mathematical, not missing API.

## The standard

Mathlib has two homotopy APIs, for chain complexes (`Homotopy`, `HomotopyEquiv`) and for continuous
maps (`ContinuousMap.Homotopy`, `ContinuousMap.HomotopyEquiv`, `Path.Homotopic`). The standard takes
their names, and for each notion the convention of the nearer one.

| Layer | Entries | Mathlib model |
| --- | --- | --- |
| Homotopy data `H f g` | `refl`, `symm`, `trans`, `symm_symm`; whiskering `compLeft`, `compRight` (algebra) or `comp` (topology); `ofEq` or `cast`; `ext`; the projections of `refl`, `symm`, `trans` as simp lemmas | `Homotopy`, `ContinuousMap.Homotopy` |
| Relation | `Homotopic f g := Nonempty (H f g)`; `Homotopic.refl`, `symm`, `trans`, `equivalence`; compatibility with composition (`comp`, or `compLeft` and `compRight`) | `ContinuousMap.Homotopic`, `homotopic` |
| Homotopy equivalence | fields `hom`, `inv`, `homotopyHomInvId`, `homotopyInvHomId` (algebra) or `toFun`, `invFun`, `left_inv`, `right_inv` (topology); `refl`, `symm`, `trans`, `symm_symm`, `ext`, `ofIso`; the laws up to homotopy (the `Sameness` template); a homotopy equivalence is a quasi-isomorphism | `HomotopyEquiv`, `ContinuousMap.HomotopyEquiv` |
| Quasi-isomorphisms, weak equivalences | identities and isomorphisms belong (`isQuasiIso_id`, `IsIso.isQuasiIso`); `comp`; two out of three as `of_precomp` and `of_postcomp`; invariance under homotopy (`Homotopy.isQuasiIso_iff`) | `QuasiIso`, `quasiIso_comp`, `quasiIso_of_comp_left` |
| Homotopy category | Mathlib's quotient category, `CategoryTheory.Quotient` | `HomotopyCategory` |

Two-out-of-three is named after the A∞ families (`of_precomp` concludes `g` from `f` and
`g.comp f`). Mathlib's `quasiIso_of_comp_left` is stated for the diagrammatic `≫`, so the same name
on an applicative `comp` means the opposite statement: this is the case of
`DGRightModuleHom.IsQuasiIso.of_comp_left`, which concludes `f` from `g` and `g.comp f`.

## Conformance

✓ a declaration of the standard name; ~ the same entry under another name; ✗ none found; (math) the
entry is not missing API but needs a hypothesis or a real proof (below).

### Homotopy data `H f g`

| Notion | API | refl | symm | trans | symm_symm | whiskering | ofEq/cast | ext | relation |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `NonUnitalStarAlgHom.Homotopy` | 34 | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ |
| `SSetPair.Homotopy` | 6 | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✓ | ✗ |
| `AInfinityBimoduleHom.Homotopy` | 50 | ✓ | ✓ | ✓ | ✗ | ✓ | ✗ | ✓ | ✗ |
| `AInfinityHom.Homotopy` | 33 | ✓ | ✗ (math) | ✗ (math) | ✗ | ✓ | ✗ | ✓ | ✗ |
| `AInfinityRightModuleHom.Homotopy` | 65 | ✓ | ✓ | ✓ | ✗ | ✓ | ✗ | ✓ | ✗ |
| `BottChainData.Continuation.Homotopy` | 29 | ✓ | ✓ | ✓ | ✗ | ~ `map` | ✗ | ✓ | ✗ |
| `ChainHypercube.Hom.Homotopy` | 35 | ✓ | ✓ | ✓ | ✗ | ✗ | ✗ | ✓ | ✗ |
| `GenLoop.HomotopyAlong` | 8 | ✓ | ✗ | ✓ | ✗ | ✗ | ✗ | ✗ | ✗ |
| `PrincipalBundle.GlobalTrivialization.Homotopy` | 9 | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | ✓ | ✓ |
| `RelGenLoop.HomotopyAlong` | 13 | ✓ | ✓ | ✓ | ✗ | ~ `map` | ✗ | ✗ | ✓ |
| `TwistingChainSystem.Homotopy` | 16 | ✓ | ✗ (math?) | ✓ | ✗ | ✗ | ✗ | ✓ | ✗ |
| `TypeDAHom.Homotopy` | 55 | ✓ | ✓ | ✓ | ✗ | ✗ | ✓ | ✓ | ✗ |
| `UngradedAInfinityBimoduleHom.Homotopy` | 38 | ✓ | ✓ | ✓ | ✗ | ✓ | ✗ | ✓ | ✗ |
| `UngradedAInfinityRightModuleHom.Homotopy` | 45 | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ | ✓ | ✗ |

### Homotopic relations

| Notion | API | refl | symm | trans | equivalence | congruence |
| --- | --- | --- | --- | --- | --- | --- |
| `ContinuousMap.Homotopy.Homotopic` | 17 | ✓ | ✓ | ✓ | ✓ | ✓ |
| `NonUnitalStarAlgHom.Homotopic` | 13 | ✓ | ✓ | ✓ | ✓ | ✓ |
| `DGAlgHom.Homotopic` | 5 | ✓ | ✓ | ✗ (math) | ✗ (math) | ~ `comp_left,comp_right` |
| `Diffeotopy.CollaredHomotopicWith` | 7 | ✓ | ✓ | ✓ | ✗ | ~ `mul_congr` |
| `Diffeotopy.Homotopic` | 10 | ✓ | ✓ | ✓ | ✓ | ~ `concat_congr,trans_congr` |
| `Diffeotopy.HomotopicWith` | 16 | ✓ | ✓ | ✓ | ✗ | ~ `mul_congr,concat_congr` |
| `Diffeotopy.IsCollaredHomotopy` | 3 | ✗ | ✓ | ✓ | ✗ | ✓ |
| `Diffeotopy.IsHomotopy` | 8 | ✓ | ✓ | ✓ | ✗ | ~ `trans_congr` |
| `GraphOfGroups.Path.Homotopic` | 24 | ✗ | ✗ | ✗ | ✓ | ✓ |
| `MappingPathFiber.Lift.Homotopic` | 7 | ✓ | ✓ | ✓ | ✓ | ✓ |
| `PrincipalBundle.GlobalTrivialization.Homotopic` | 5 | ✓ | ✓ | ✓ | ~ `setoid` | ✗ |
| `RelGenLoop.Homotopic` | 9 | ✓ | ✓ | ✓ | ~ `equiv` | ✗ |
| `SerreGraph.Path.Homotopic` | 14 | ✗ | ✗ | ✗ | ✗ | ✓ |

### Homotopy equivalences

| Notion | API | refl | symm | trans | symm_symm | ext | ofIso | → quasi-iso |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `CategoryTheory.SimplicialObject.HomotopyEquiv` | 53 | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ |
| `LinearMap.FilteredHomotopyEquiv` | 42 | ✓ | ✓ | ✓ | ✓ | ✓ | ~ `ofLinearEquiv` | ✗ |
| `ChainHypercube.HomotopyEquiv` | 35 | ✓ | ✓ | ✗ | ✓ | ✓ | ~ `ofVertex` | ✗ |
| `FiberHomotopyEquiv` | 60 | ✓ | ✓ | ✓ | ✓ | ✗ | ✓ | ✗ |
| `LinearHomotopyEquiv` | 26 | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | ✗ |
| `StarHomotopyEquiv` | 19 | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | ✗ |

### Quasi-isomorphisms and weak equivalences

| Notion | API | identity, isos | comp | of_precomp | of_postcomp | homotopy invariance |
| --- | --- | --- | --- | --- | --- | --- |
| `AInfinityBimoduleHom.IsQuasiIso` | 7 | ✓ `isQuasiIso_id` | ✓ | ✓ | ✓ | ✓ `Homotopy.isQuasiIso_iff` |
| `AInfinityHom.IsQuasiIso` | 20 | ✓ `isQuasiIso_id` | ✓ | ✓ | ✓ | ✓ `Homotopy.isQuasiIso_iff` |
| `AInfinityRightModuleHom.IsQuasiIso` | 6 | ✓ `isQuasiIso_id` | ✓ | ✓ | ✓ | ✓ `Homotopy.isQuasiIso_iff` |
| `DGRightModuleCat.IsQuasiIso` | 4 | ✓ `isQuasiIso_of_isIso` | ✓ | ✗ | ✗ | ✗ |
| `DGRightModuleHom.IsQuasiIso` | 8 | ✓ `isQuasiIso_id` | ✓ | ~ `of_comp_right` | ~ `of_comp_left` | ✗ |
| `ContinuousMap.IsWeakHomotopyEquivalence` | 53 | ✓ `id` | ✓ | ✓ | ✓ | ✗ |
| `SSet.IsWeakHomotopyEquivalence` | 11 | ✓ `of_isIso` | ✓ | ✓ | ✓ | ✓ `of_homotopy` |

### Left out of the check

| Notion | Why |
| --- | --- |
| `SSet.PtSimplex.Homotopy` | a homotopy of pointed simplices, inside the homotopy groups' construction |
| `CoherentCubeHomotopies` | coherence data on cubes, not a homotopy between two maps |
| `Floer.IsSmoothBasedHomotopy` | a property of a map, not homotopy data |
| `GraphOfGroups.HomotopyPathFrom` | homotopy classes of paths from a vertex (a quotient type) |
| `TwistingChainSystem.MarkedHomotopy` | marked variant used for Moore cocycles |
| `MonoidHomotopy` | an abbrev for Mathlib's ContinuousMap.HomotopyWith: Mathlib's API by reuse |
| `PrincipalBundle.GlobalTrivialization.HomotopyRel` | an abbrev, a subtype of Homotopy |
| `TwoTermComplex.IsLocalQuasiIso` | a local condition for stacks, not a class of maps closed under composition |
| `IsHomotopyEquivTmul` | a proposition about one tensor product, no API |

### Homotopy categories

7 of the 10 rest on Mathlib's quotient category: `PointedHomotopyCat`, `ParacompactHomotopyCat`
(`CategoryTheory.Quotient`), `CurvedDuplex.HomotopyCategory`, `MatrixFactorization.HomotopyCategory`,
`TotallyAcyclicComplex.HomotopyCategory` (quotients by an ideal), and `PointedCWHomotopyCat`,
`ExactStructure.CompleteResolutionHomotopyCategory` (full subcategories of such quotients). Three are
wrapper structures with their own category instance: `DGHomotopyCategory`,
`AInfinityHomotopyCategory`, `SimplicialHomotopyCategory`.

## Gaps

**Missing API, with a sibling that has it** (cheap, by analogy):

- `symm_symm`: 8 of the 9 homotopy-data notions with a `symm` lack it; only
  `NonUnitalStarAlgHom.Homotopy` states it.
- The relation layer: 11 of the 14 homotopy-data notions have no `Homotopic` relation, among them
  the five A∞ homotopies; `equivalence` is missing for 5 of the 13 relations (besides
  `DGAlgHom.Homotopic`, below) and under another name (`setoid`, `equiv`) for 2.
- `GenLoop.HomotopyAlong.symm`: the relative version `RelGenLoop.HomotopyAlong` has it
  (`ContinuousMap.Homotopy.symm` along `γ.symm`).
- `ChainHypercube.Hom.Homotopy` has no whiskering, and so `ChainHypercube.HomotopyEquiv` has no
  `trans`.
- `PrincipalBundle.GlobalTrivialization.Homotopy` has no `refl`, `symm`, `trans` of its own; its
  relation `Homotopic` has them.
- Homotopy equivalences: no notion states that a homotopy equivalence is a quasi-isomorphism, and
  none states its laws up to homotopy; `ofIso` is missing for `LinearHomotopyEquiv` and
  `StarHomotopyEquiv`, `ext` for `FiberHomotopyEquiv`.
- Quasi-isomorphisms: two out of three for `DGRightModuleCat.IsQuasiIso`, invariance under
  homotopy for the two DG right-module classes.

**Mathematical gaps:**

- `AInfinityHom.Homotopy` has no `symm` or `trans`. A homotopy is a coderivation along `(f, g)`;
  its negative is again one along `(f, g)`, not along `(g, f)`. That homotopy of A∞ morphisms is an
  equivalence relation is a theorem, not a formula. The module versions have both: their homotopies
  are linear.
- `DGAlgHom.Homotopic` (polynomial homotopy) has no `trans`: it is transitive when the source is a
  Sullivan algebra, so the entry needs that hypothesis.
- `TwistingChainSystem.Homotopy` has no `symm`; its `trans` is associative and unital on the nose.
  An inverse homotopy needs solving a continuation equation; to be confirmed.

**Naming:** `DGRightModuleHom.IsQuasiIso.of_comp_left` and `of_comp_right` are the A∞ families'
`of_postcomp` and `of_precomp`.

## Reuse

`MonoidHomotopy` is an `abbrev` for Mathlib's `ContinuousMap.HomotopyWith` with the monoid
condition, so it has Mathlib's API with no copy. For homotopies of continuous maps with a property,
that is the form to follow.

## How this was made

From the dataset of Tau Ceti `7a603b6` (19 December 2026): the project's declarations whose name
contains a homotopy or quasi-isomorphism word and whose type is a type or a proposition (90), sorted
by their signatures; for each, the names in its namespace (and its parent's, for the relation and the
identity lemmas), compared with the standard and with the alternative names listed. A ✗ means no
declaration of that name, not that no proof of the fact exists: an entry under an unlisted name, or
proved inline, shows as ✗. The mathematical gaps were judged by reading the definitions.
