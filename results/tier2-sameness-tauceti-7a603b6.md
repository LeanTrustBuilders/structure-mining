# Laws up to a sameness

For each family: what may say that two of its members are the same (a setoid, a `Prop`-valued
relation, a type `T` with `Nonempty (T x y)`), whether it is an equivalence compatible with the
family's operations (level 2), the laws no tactic proved as equations, stated up to it (level 1),
and the definitions giving isomorphisms between expressions in the family's operations
(coherence data). Outcomes: `present (lemma)`; `rfl`, `derived`, `simp`: proved, no lemma states it;
`open`: not proved (an agent's task, or false); `n/a`: does not elaborate for this candidate.

## TopologicalGroupExtension

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `TopologicalGroupExtension.continuousEquivSetoid` | setoid | by construction | by construction | by construction |  | present (continuousEquivSetoid_map) | present (continuousEquivSetoid_comap) |

Up to it: `comap_id~continuousEquivSetoid` open; `comap_comp~continuousEquivSetoid` open.

## SmoothEmbedding

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `IsHomologyCobordism` | relation | n/a | n/a | n/a |  | n/a | n/a |
| `SmoothEmbedding.Concordance` | type | `Concordance.refl` | `Concordance.symm` | `Concordance.trans` |  | n/a | n/a |
| `SmoothEmbedding.Concordant` | relation | n/a | n/a | n/a |  | n/a | n/a |
| `SmoothEmbedding.Concordant.setoid` | setoid | by construction | by construction | by construction |  | n/a | n/a |
| `SmoothEmbedding.ContinuousAmbientIsotopic` | relation | present (refl) | derived | present (trans) |  | open | open |
| `SmoothEmbedding.ContinuousAmbientIsotopic.setoid` | setoid | by construction | by construction | by construction |  | n/a | n/a |
| `SmoothEmbedding.HomologyConcordant` | relation | n/a | n/a | n/a |  | n/a | n/a |
| `SmoothEmbedding.SmoothAmbientIsotopic` | relation | n/a | n/a | n/a |  | n/a | n/a |
| `SmoothEmbedding.SmoothAmbientIsotopic.setoid` | setoid | by construction | by construction | by construction |  | n/a | n/a |

Coherence isomorphisms: `SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairModelIso`, `SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceSignLocalSystemIso`, `SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceSignLocalSystemIsoOfComp`, `SmoothEmbedding.IsNondegenerateCriticalSubmanifold.singularHomologyIsoSublevelPairOfManifoldMorseIndexEqZero`.

## Diffeology.DSmoothEquiv


Coherence isomorphisms: `Diffeology.DSmoothEquiv.toDiffCatIso`.

## AInfinityAlgebra


Coherence isomorphisms: `AInfinityAlgebra.PositiveHochschild.cohomologyIso`.

## Isogeny


Coherence isomorphisms: `Isogeny.formalGroupIso`.

## Huber.PairOfDefinition


Coherence isomorphisms: `Huber.PairOfDefinition.Presentation.completionLocObjCommRingCatIso`.

## ContinuousRep

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ContinuousRep.Iso` | type | `Iso.refl` | `Iso.symm` | `Iso.trans` |  | open | open |

Coherence isomorphisms: `ContinuousRep.IsLiftOf.toIso`, `ContinuousRep.Iso.detLineRep`, `ContinuousRep.Iso.ofEquiv`, `ContinuousRep.Iso.ofHomInv`, `ContinuousRep.Iso.refl`, `ContinuousRep.Iso.symm`, `ContinuousRep.Iso.trans`, `ContinuousRep.detLineRepDualIso` and 3 more.

## Comodule.Hom


Coherence isomorphisms: `ComoduleCat.ofConvolutionModuleCatCompForget₂Iso`, `ComoduleCat.ofModuleCatCompForget₂Iso`.

## DGRightModuleCat


Coherence isomorphisms: `DGRightModuleCat.DerivedCategory.cohomologyFunctorFactors`, `DGRightModuleCat.DerivedCategory.restrictScalarsComp`, `DGRightModuleCat.DerivedCategory.restrictScalarsFactors`, `DGRightModuleCat.DerivedCategory.restrictScalarsId`, `DGRightModuleCat.DerivedCategory.truncLEFunctorFactors`, `DGRightModuleCat.IsConcentratedInDegreeZero.classicalDGLocalSystemIso`, `DGRightModuleCat.degreeZeroCompForgetIso`, `DGRightModuleCat.degreeZeroIso` and 11 more.

## ProfiniteGroupExtension

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ProfiniteGroupExtension.continuousEquivSetoid` | setoid | by construction | by construction | by construction |  | present (continuousEquivSetoid_map) |  |

Up to it: `map_id~continuousEquivSetoid` open; `map_comp~continuousEquivSetoid` open.

## CospanDbl.Cospan


Coherence isomorphisms: `CospanDbl.coprodCospanCompApexIso`, `CospanDbl.coprodCospanCompIso`, `CospanDbl.sumCospanCompApexIso`.

## TypeDStructure


Coherence isomorphisms: `TypeDStructure.boxCochainComplexIsoCoefficientCochainComplex`, `TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`, `TypeDStructure.boxCochainFunctorIso`.

## RelationalConfiguration

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FirstOrder.Language.Fragment.typeSpectrumSetoid` | setoid | by construction | by construction | by construction |  | n/a | n/a |
| `RelationalConfiguration.bfEquivSetoid` | setoid | by construction | by construction | by construction |  | n/a | n/a |
| `RelationalConfiguration.isoSetoid` | setoid | by construction | by construction | by construction |  | open | present (isoSetoid_reductConfiguration) |

Up to it: `map_id~isoSetoid` open; `map_comp~isoSetoid` open.

## ExactEquiv


Coherence isomorphisms: `ExactEquiv.qCompareQMapIso`, `ExactEquiv.qMapCompIso`, `ExactEquiv.qMapIdIso`, `ExactEquiv.qMapNatIso`, `ExactEquiv.qMapSquareIso`.

## NormalCrystal

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `NormalCrystal.SimilarityHom` | type | none | none | none |  | n/a |  |
| `NormalCrystal.StrictIso` | type | `StrictIso.refl` | `StrictIso.symm` | `StrictIso.trans` |  | open |  |

Coherence isomorphisms: `NormalCrystal.StrictIso.congrLeft`, `NormalCrystal.StrictIso.congrRight`, `NormalCrystal.StrictIso.dual`, `NormalCrystal.StrictIso.ofBijective`, `NormalCrystal.StrictIso.refl`, `NormalCrystal.StrictIso.symm`, `NormalCrystal.StrictIso.toIso`, `NormalCrystal.StrictIso.trans` and 1 more.

## CStarAction

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `CStarAction.IsEquivariant` | relation | open | open | open |  | open | open |

## ContinuationSystem


Coherence isomorphisms: `ContinuationSystem.colimitPageXIsoCokernelColimMap`, `ContinuationSystem.colimitPageXIsoCokernelColimMapOfCohomologyGradingEqBot`, `ContinuationSystem.homologyIsoOfEquiv`, `ContinuationSystem.indexCohomologyHomologyNatIso`, `ContinuationSystem.indexSpectralSequenceFunctorObjPageXIso`, `ContinuationSystem.indexSpectralSequenceFunctorObjPageXIsoAbutmentGradedOfIsZero`, `ContinuationSystem.indexSpectralSequenceFunctorObjSecondPageXIso`, `ContinuationSystem.indexSpectralSequenceFunctorPageXNatIsoAbutmentGraded` and 3 more.

## AlgebraicGeometry.RigidifiedIso


Coherence isomorphisms: `AlgebraicGeometry.Descent.canonicalRigidifiedTransition`, `AlgebraicGeometry.RigidifiedIso.pullback`, `AlgebraicGeometry.RigidifiedIso.pullbackComp`, `AlgebraicGeometry.RigidifiedIso.pullbackCongr`, `AlgebraicGeometry.RigidifiedIso.pullbackId`, `AlgebraicGeometry.RigidifiedIso.refl`, `AlgebraicGeometry.RigidifiedIso.symm`, `AlgebraicGeometry.RigidifiedIso.trans`.

## DGTwistedObject


Coherence isomorphisms: `DGTwistedObject.coneCompIso`, `DGTwistedObject.coneIsoOfHomotopy`, `DGTwistedObject.coneRotateIso`, `DGTwistedObject.coneTriangleRotateIso`, `DGTwistedObject.coneTriangleShiftIso`, `DGTwistedObject.dgHomComplexIsoOfTwistEqZero`, `DGTwistedObject.extensionIsoOfHomotopy`, `DGTwistedObject.extensionIsoOfIso` and 2 more.

## GradedObject.TwistingCocycle

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `GradedObject.TwistingCocycle.Gauge` | type | `Gauge.refl` | `Gauge.symm` | none |  |  | n/a |

## GTree

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `GTree.Dominates` | relation | present (refl) | open | present (trans) |  |  | open |
| `GTree.Refines` | relation | n/a | n/a | n/a |  |  | n/a |
| `GTree.SameDeformationSpace` | relation | present (refl) | present (symm) | present (trans) |  |  | open |

## FactorSet

| Sameness | Kind | refl | symm | trans | comp | map | comap |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `FactorSet.IsCohomologous` | relation | n/a | n/a | n/a |  | n/a | n/a |
| `FactorSet.IsContCohomologous` | relation | open | open | open |  | open | open |
| `FactorSet.isCohomologousSetoid` | setoid | by construction | by construction | by construction |  | n/a | n/a |

## No sameness found

KnotCobordism, LinearHomotopyEquiv, CrossedSystem, GradedExactEquiv, StagedPartial, PairColorSystem, GradedPairEquiv, SquareZeroExtension, FiberHomotopyEquiv, Deformation.FramedLift, SkewAdjointCliffordSystem, StarHomotopyEquiv, SplitTitsSystem, Forcing.CompletionMap, DGHom, AInfinityCategory, HasseSchmidtDerivation, LyndonLength.
