# Detection benchmark: known cases in Mathlib 0c200c9

Each row is a structure of the catalogue and a Mathlib family known to carry it (`benchmark/mathlib-cases.json`), and whether the tier 0 report finds it (`structure_probes.py --check`).

| Structure | Case | Expected | Found |
| --- | --- | --- | --- |
| Category | kernels | family: ProbabilityTheory.Kernel, roles: comp, id | ✓ all roles |
| Category | equivalences | family: Equiv, roles: comp, id | ✓ all roles |
| Groupoid | equivalences | family: Equiv, roles: comp, id, inverse | ✓ all roles |
| Groupoid | measurable equivalences | family: MeasurableEquiv, roles: comp, id, inverse | ✓ all roles |
| Groupoid | homeomorphisms | family: Homeomorph, roles: comp, id, inverse | ✓ all roles |
| Category up to a sameness | equivalences of categories |  | tier 2 found by the sameness report of tier 2 |
| Symmetric monoidal | kernels with ∥ₖ | family: ProbabilityTheory.Kernel, roles: tensor×, swap× | ✓ all roles |
| Symmetric monoidal | measurable equivalences | family: MeasurableEquiv, roles: tensor×, associator×, swap×, unitor× | ✓ all roles |
| Symmetric monoidal | equivalences of types (Monoidal example) | family: Equiv, roles: tensor×, associator×, swap×, unitor× | ✓ all roles |
| Two monoidal structures | equivalences with × and ⊕ | family: Equiv, roles: tensor×, tensor⊕ | ✓ all roles |
| Cartesian | linear maps | family: LinearMap, roles: pairing, projection | ✓ all roles |
| Copy-discard, Markov | kernels | family: ProbabilityTheory.Kernel, roles: copy, discard | ✓ all roles |
| Copy-discard, Markov | SFinKer's instance | instance: CategoryTheory.CopyDiscardCategory | ✓  |
| Additive with biproducts | linear maps | family: LinearMap, roles: injection×, projection, pairing, copairing× | ✓ all roles |
| Dagger | matrices with conjTranspose | family: Matrix, roles: inverse | ✓ all roles |
| Pairing and adjoints | dot product | pattern: pairing, decl: dotProduct, laws: additive, homogeneous, symmetric | ✓ found |
| Closed | tensor-hom currying | pattern: curry, decl: TensorProduct.curry | ✓ found |
| Monad, Kleisli | the Giry monad | family: MeasureTheory.Measure, roles: unit, bind, join, map | ✓ all roles |
| Monad, Kleisli | probability mass functions | family: PMF, roles: unit, bind | ✓ all roles |
| Monad, Kleisli | filters | family: Filter, roles: bind, join | ✓ all roles |
| Galois connection | submodules | family: Submodule, roles: map, comap | ✓ all roles |
| Indexed poset | sets, image and preimage | family: Set, roles: map, comap | ✓ all roles |
| Monoid or semilattice action | stopped processes | pattern: action, decl: MeasureTheory.stoppedProcess, laws: composition | ✓ found |
| Monoid or semilattice action | indicators | pattern: action, decl: Set.indicator, laws: composition | ✓ found |
| Graded by a monoid | Lipschitz maps | pattern: graded, decl: LipschitzWith, laws: composition, identity, monotone | ✓ found |
| Graded by a monoid | Hölder maps | pattern: graded, decl: HolderWith, laws: composition | ✓ found |
| Functor between families | functions into kernels | pattern: functor, decl: ProbabilityTheory.Kernel.deterministic, laws: composition, identity | ✓ found |
| Universal property | free groups | pattern: universal, decl: FreeGroup.lift, laws: unit, uniqueness | ✓ found |
| Universal property | polynomial evaluation | pattern: universal, decl: MvPolynomial.aeval, laws: unit, uniqueness | ✓ found |
| Site and sheaf | matching families on presieves | restriction: CategoryTheory.Presieve.FamilyOfElements.restrict | ✓  |
| Site and sheaf | measurable covers (Sheaf example) | restriction: MeasureTheory.Measure.restrict, locality: True | ✓ MeasureTheory.Measure.InnerRegularWRT.of_restrict, MeasureTheory.Measure.ext_of_biUnion_eq_univ |
| Localization operator (nucleus) | localization by stopping times | operator: ProbabilityTheory.Locally, laws: monotone, inflationary, idempotent, meets | ✓ all laws |
| Filter of restrictions, germs | neighbourhoods | pattern: filter, decl: nhds, laws: transitive, eventual equality | ✓ found |
| Filter of restrictions, germs | almost everywhere | pattern: filter, decl: MeasureTheory.ae, laws: eventual equality | ✓ found |
| Axioms without completeness (graphoid) | conditional independence | pattern: ternary, decl: ProbabilityTheory.CondIndep, laws: symmetry | ✓ found |

34 found, 0 missed, 1 left to tier 2
