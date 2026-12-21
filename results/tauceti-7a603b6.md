# Structure probes: TauCeti 7a603b6

Scope `project`; statement facet: signature (fallback: binder roles guessed).

## Ranking

| family | kind | score | gaps | no instance | users | consumers |
| --- | --- | --- | --- | --- | --- | --- |
| TauCeti.SmoothEmbedding | shape | 85.25 | copy–tensor×, of_function–id, tensor×–id, map–act.id, comap–act.id, map–comap | False | 77 | 0 |
| TauCeti.TopologicalGroupExtension | shape | 77.94 | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap | False | 22 | 0 |
| TauCeti.Diffeology.DSmoothEquiv | shape | 62.92 | tensor×–comp, tensor×–id, swap×–tensor×, associator×–tensor× | True | 67 | 0 |
| AlgebraicGeometry.Scheme.ConstructibleStratification | shape | 57.17 | map–comap, map–act.comp, map–act.id, comap–act.comp, comap–act.id | False | 11 | 0 |
| TauCeti.AInfinityAlgebra | shape | 55.4 | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap | False | 14 | 0 |
| TauCeti.KnotCobordism | shape | 52.46 | inverse–comp, map–act.comp, map–act.id, comap–act.comp, comap–act.id | False | 17 | 0 |
| TauCeti.Isogeny | shape | 46.92 | inverse–id | True | 357 | 0 |
| TauCeti.Huber.PairOfDefinition | shape | 43.02 | map–act.id, comap–act.comp, comap–act.id, map–comap | False | 10 | 0 |
| TauCeti.LinearHomotopyEquiv | shape | 37.93 | comp–id, inverse–comp, inverse–id | True | 21 | 0 |
| TauCeti.ContinuousRep | shape | 35.08 | map–act.comp, map–act.id | False | 99 | 0 |
| TauCeti.CrossedSystem | shape | 34.37 | comap–act.comp, comap–act.id, map–comap | False | 51 | 0 |
| TauCeti.HolderSpace | shape | 33.87 | unit–map, map–act.id | False | 69 | 1 |
| TauCeti.GradedExactEquiv | shape | 33.82 | comp–id, inverse–comp, inverse–id | True | 9 | 0 |
| TauCeti.StagedPartial | shape | 31.7 | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap | False | 7 | 0 |
| TauCeti.PairColorSystem | shape | 31.27 | map–act.comp, map–act.id, map–comap | False | 16 | 0 |
| TauCeti.Comodule.Hom | shape | 29.48 | projection–pairing, pairing–comp | False | 147 | 0 |
| TauCeti.GradedPairEquiv | shape | 28.68 | comp–id, inverse–comp, inverse–id | True | 10 | 0 |
| TauCeti.SquareZeroExtension | shape | 28.45 | map–act.comp, map–act.id | False | 42 | 0 |
| TauCeti.DGRightModuleCat | shape | 28.04 | comap–act.comp | False | 207 | 0 |
| TauCeti.FiberHomotopyEquiv | shape | 27.68 | comp–id, inverse–comp, inverse–id | True | 9 | 0 |

## Families by shape

| family | roles | acting |
| --- | --- | --- |
| → | codiagonal: 1, comp: 2, copairing×: 1, copairing⊕: 2, copy: 2, discard: 1, pairing: 1, projection: 1, swap×: 4, swap⊕: 3 |  |
| TauCeti.SmoothEmbedding | comap: 1, copy: 1, id: 1, injection×: 1, injection⊕: 2, map: 1, of_function: 1, tensor×: 1 | → |
| TauCeti.Comodule.Hom | comp: 1, copairing×: 1, id: 1, injection×: 2, map: 1, pairing: 1, projection: 2 | →ₗc[·] |
| TauCeti.Diffeology.DSmoothEquiv | associator×: 1, comp: 1, id: 1, inverse: 1, projection: 2, swap×: 1, tensor×: 1 |  |
| LinearMap | comp: 1, injection×: 1, inverse: 1, map: 1, projection: 2, swap×: 4 | Subalgebra |
| Matrix | comap: 3, copairing×: 1, inverse: 1, map: 2, of_function: 5 | →, ↪ |
| TauCeti.StrictPseudoDoubleFunctor | comp: 1, copy: 1, id: 1, pairing: 1, projection: 2 |  |
| ContMDiffAddMonoidMorphism | comp: 1, id: 1, injection×: 2, projection: 2 |  |
| ContMDiffMonoidMorphism | comp: 1, id: 1, injection×: 2, projection: 2 |  |
| ContinuousLinearMap | inverse: 4, map: 5, projection: 2, swap×: 4 | → |
| Equiv | codiagonal: 1, injection×: 4, injection⊕: 1, swap×: 2 |  |
| TauCeti.CoefficientSemifieldHom | comp: 1, id: 1, pairing: 1, projection: 2 |  |
| TauCeti.Isoclinism | comp: 1, id: 1, injection×: 1, inverse: 1 |  |
| TauCeti.KnotCobordism | comap: 1, comp: 1, inverse: 1, map: 1 | TauCeti.SmoothEmbedding.Concordance |
| AddMonoidHom | id: 2, injection×: 3, projection: 2 |  |
| ContinuousMulEquiv | discard: 1, projection: 1, tensor×: 1 |  |
| Flow | injection×: 1, map: 1, pairing: 1 | ≃ₜ |
| LieModuleHom | injection×: 2, pairing: 1, projection: 2 |  |
| LinearMap.BilinForm | copy: 1, injection×: 2, pairing: 1 |  |
| MeasureTheory.Measure | bind: 1, comap: 1, map: 1 | →, →* |

## Interaction gaps

| family | pairs with no theorem |
| --- | --- |
| MeasureTheory.Measure | bind–map, map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.SmoothEmbedding | copy–tensor×, of_function–id, tensor×–id, map–act.id, comap–act.id, map–comap |
| → | copy–comp, discard–comp, copy–discard, copy–swap×, projection–pairing, pairing–comp |
| AddGroupExtension | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| AlgebraicGeometry.Scheme.ConstructibleStratification | map–comap, map–act.comp, map–act.id, comap–act.comp, comap–act.id |
| GroupExtension | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.AInfinityAlgebra | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.Forcing.CompletionMap | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.KnotCobordism | inverse–comp, map–act.comp, map–act.id, comap–act.comp, comap–act.id |
| TauCeti.LSCategoricalCover | map–comap, map–act.comp, map–act.id, comap–act.comp, comap–act.id |
| TauCeti.SkewAdjointCliffordSystem | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.StagedPartial | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.TopologicalGroupExtension | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap |
| TauCeti.Diffeology.DSmoothEquiv | tensor×–comp, tensor×–id, swap×–tensor×, associator×–tensor× |
| TauCeti.Huber.PairOfDefinition | map–act.id, comap–act.comp, comap–act.id, map–comap |
| OpenNormalSubgroup | map–act.id, comap–act.id, map–comap |
| Set | map–act.comp, map–act.id, map–comap |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp–id, inverse–comp, inverse–id |
| TauCeti.CrossedSystem | comap–act.comp, comap–act.id, map–comap |
| TauCeti.ExactEquiv | comp–id, inverse–comp, inverse–id |

## Leak

| family | theorems | leaky | most leaked |
| --- | --- | --- | --- |
| TauCeti.HopfIdeal | 456 | 147 | BialgHom.toAlgHom (57), Ideal.comap (35), Submodule.restrictScalars (32), BialgHom.comp (29) |
| TauCeti.DGRightModuleCat | 166 | 136 | TauCeti.isDGAlgebra_trivialGrading (136), TauCeti.IsDGBimodule.isDGRightModule (32), TauCeti.trivialGrading (32) |
| TauCeti.Isogeny | 335 | 128 | WeierstrassCurve.Affine.FunctionField (90), WeierstrassCurve.Affine.CoordinateRing (89), WeierstrassCurve.Affine.polynomial (89), Nat.cast_inj (29) |
| TauCeti.DGHom | 221 | 85 | CategoryTheory.GradedObject.mapTrifunctor (85), CategoryTheory.bifunctorComp₂₃ (85), CategoryTheory.MonoidalCategory.tensoringLeft (37), HomologicalComplex.single (13) |
| TauCeti.AlgebraicGeometry.LineBundleClass | 431 | 74 | TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (57), TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (43), TauCeti.AlgebraicGeometry.InvertibleSheaf (42), CategoryTheory.ObjectProperty.ι (11) |
| TauCeti.StrictDoubleCategory | 595 | 62 | TauCeti.DoubleCategoryStruct.Cell.cast (39), TauCeti.DoubleCategoryStruct.transpose_cast (20), TauCeti.DoubleCategoryStruct.transpose (19) |
| TauCeti.DGBimoduleCat | 105 | 52 | TauCeti.BalancedTensorProduct (46), TauCeti.IsDGBimodule.isDGRightModule (20), TauCeti.BalancedTensorProduct.differential (17), TauCeti.BalancedTensorProduct.grading (15) |
| Set | 242 | 48 | Topology.RelCWComplex.skeletonLT (24), MapClusterPt (11), Metric.infEDist (9), IsIntegralCurveOn (4) |
| TauCeti.AInfinityHom | 125 | 45 | TauCeti.ReducedTensorWords (32), LinearMap.comp_assoc (7), LinearMap.id_comp (4), TauCeti.InternalGrading.shift (4) |
| TauCeti.PseudoDoubleFunctor | 114 | 42 | TauCeti.PrelaxDoubleFunctor.comp (16), TauCeti.Globular (10), TauCeti.LaxDoubleFunctor.comp (9), TauCeti.PrelaxDoubleFunctor.mapGlobular (8) |
| TauCeti.TLDiagram | 98 | 39 | TauCeti.PlanarMatching (26), TauCeti.PlanarMatching.nested (22), TauCeti.PlanarMatching.append (15), TauCeti.PlanarMatching.glueMiddleCircles (14) |
| TauCeti.Isogeny.Hom | 129 | 38 | TauCeti.Isogeny.comp (21), TauCeti.Isogeny.id (10), TauCeti.Isogeny.dual (8), WeierstrassCurve.Affine (2) |
| TauCeti.FormalGroupHom | 66 | 36 | PowerSeries.subst (27), PowerSeries.X (21), PowerSeries.subst_X (6), PowerSeries.constantCoeff (5) |
| TauCeti.SplitK0 | 310 | 34 | TauCeti.SplitK0 (19), TauCeti.splitRelations (15), TauCeti.PresentedK0.of (2) |
| TauCeti.Stack.Stackification.Obj | 68 | 32 | CategoryTheory.Limits.cospan (27), CategoryTheory.Limits.WalkingCospan (27), CategoryTheory.Limits.pullback.condition (18), CategoryTheory.Pseudofunctor.DescentData.pullFunctor (12) |
| TauCeti.ContMDiffAlmostComplexStructureFamily | 43 | 31 | Bundle.Pullback (27), ContMDiffMap.snd (11), TauCeti.verticalTangentBundle (11), Structomorph.contMDiff_borderedHolomorphic (9) |
| CategoryTheory.Functor | 140 | 29 | CategoryTheory.InducedWideCategory (11), AugmentedSimplexCategory.inclusion (10), SimplexCategory.inclusion_obj_ordinalSumRightObj (7), SimplexCategory.ordinalSumRightObj (7) |
| TauCeti.AlgebraicGeometry.EllipticCurveGeom | 71 | 29 | CategoryTheory.Limits.pullbackSection (18), CategoryTheory.Limits.HasPullback (12), CategoryTheory.Limits.pullback.snd (3) |
| TauCeti.AlgebraicGeometry.PointedPrestableFamily | 90 | 28 | CategoryTheory.Limits.HasPullback (21), CategoryTheory.Limits.cospan (14), CategoryTheory.Limits.PullbackCone.mk (14), CategoryTheory.Limits.WalkingCospan (14) |
| TauCeti.ContinuousRep | 82 | 26 | Continuous.snd (16), Continuous.fst (16), Representation.prod (8), IsOpenMap (2) |

## Inline uses

| definition | family | sites | modules | lemmas reached by unfolding it (def/defeq sites) |
| --- | --- | --- | --- | --- |
| TauCeti.ParabolicC2HolderSpace.timeExtension |  | 77 | 31 | TauCeti.ParabolicC2HolderSpace.hasSpatialFDerivAt (32/0), TauCeti.ParabolicSpaceTime.time_slabMk (31/0), TauCeti.ParabolicC2HolderSpace.hasSpatialSecondFDerivAt (30/0), TauCeti.ParabolicSpaceTime.space_slabMk (22/0) |
| TauCeti.AdditiveGroup.groupScheme |  | 76 | 49 | TauCeti.CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_comp_eqToHom_iff (11/0), TauCeti.CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff (10/0), TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain (10/0), CommHopfAlgCat.hom_ext_of_preimage_unop_eq (7/0) |
| TauCeti.serreKostantForm |  | 65 | 20 | TauCeti.MinusculeWeightTable.isNilpotent_rep_serreRootGenerator (54/0), TauCeti.MinusculeWeightTable.rep_kostantForm_mem_lattice (18/0), TauCeti.E6Minuscule.coe_rootSubgroupPoints (12/0), _private.TauCeti.Algebra.Lie.E6.Minuscule.Realization.0.TauCeti.E6Minuscule.rootAction_eq (5/0) |
| TauCeti.DiagonalizableGroup.groupScheme |  | 59 | 40 | CommHopfAlgCat.hom_ext_of_preimage_unop_eq (6/0), CommHopfAlgCat.preimage_unop_comp_eq_of_hopfSpec_map_comp_eq (6/0), TauCeti.CommHopfAlgCat.hopfSpec_map_comp_quotientSpecι (5/0), TauCeti.CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff (5/0) |
| TauCeti.GeneralLinear.groupScheme |  | 59 | 44 | TauCeti.CommHopfAlgCat.quotientSpecMapOfLe_comp_quotientSpecι (14/0), TauCeti.CommHopfAlgCat.eqToHom_comp_quotientSpecι (13/0), TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain (10/0), TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_comp_eqToHom_iff (6/0) |
| TauCeti.GroupPresentation.relators |  | 59 | 26 | TauCeti.Relator.toWord_mul (52/0), TauCeti.Relator.toWord_gen (52/0), TauCeti.Relator.toWord_pow (52/0), TauCeti.Relator.toWord_inv (48/0) |
| TauCeti.dgCompZero | TauCeti.DGHom | 54 | 25 | TauCeti.DGHomotopyCategory.homOf_comp_eq_homOf_of_dgComp_eq (9/0), TauCeti.dgComp_dgId (7/0), TauCeti.dgComp_zero (7/0), TauCeti.DGTwistedObject.dgDifferential_coneHomOfHomotopy_dgId_zero (3/0) |
| TauCeti.SymplecticForm.floerSobolevOperator |  | 50 | 31 | TauCeti.SymplecticForm.memLp_endModelRotation_and_floerJetCoeff_of_contDiff (17/0), TauCeti.jetOperator_comp_comp_operatorMultiplication_eq_id (15/0), TauCeti.Floer.PSSPlane.memLp_endRotation_and_floerJetCoeff (12/0), TauCeti.SymplecticForm.finiteDimensional_ker_jetOperator_floerConformalJetCoeff (8/0) |
| TauCeti.jacobiGlaisherTau |  | 48 | 8 | TauCeti.nevilleTheta_undef (19/0), TauCeti.nevilleTheta_n_add_mul_nevilleTheta_n_sub (7/0), TauCeti.nevilleTheta_n_zero (5/0), TauCeti.nevilleTheta_n (4/0) |
| TauCeti.perimeter |  | 48 | 33 | TauCeti.variationMeasure_preimage_coe (7/0), TauCeti.weightedVariation_eq_lintegral_variationMeasure (5/0), TauCeti.locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary (4/0), TauCeti.variationMeasure_eq_zero_of_not (3/0) |
| TauCeti.ValuationSpectrum.closedPolydisc |  | 42 | 14 | TauCeti.ValuationSpectrum.taylorHom_mem_powerBoundedSubring (8/0), TauCeti.ValuationSpectrum.mem_rationalSubset_iff (6/0), TauCeti.ValuationSpectrum.mem_spaRationalFamily_iff (6/0), TauCeti.ValuationSpectrum.spaComap_val (5/0) |
| TauCeti.localHomologyMap |  | 39 | 30 | TopPair.ofSubsetMap_fst (10/0), TopPair.singularKronecker_naturality (8/0), TopPair.singularHomologyMap_comp (7/0), TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom (4/0) |
| TauCeti.QuantizedEnvelopingAlgebra.simpleK |  | 38 | 11 | TauCeti.QuantizedEnvelopingAlgebra.k_zero (19/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_k (19/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_e_mul_k_neg (18/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_f_mul_k_neg (18/0) |
| TauCeti.QuantizedEnvelopingAlgebra.simpleKInv |  | 38 | 11 | TauCeti.QuantizedEnvelopingAlgebra.k_mul_k (20/0), TauCeti.QuantizedEnvelopingAlgebra.k_zero (19/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_e_mul_k_neg (18/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_f_mul_k_neg (18/0) |
| TauCeti.PrelaxDoubleFunctor.mapGlobular |  | 37 | 13 | TauCeti.PseudoDoubleCategoryStruct.Cell.cast_rfl (18/0), TauCeti.PseudoDoubleCategory.vcomp_cast_left (11/0), TauCeti.PseudoDoubleCategory.vcomp_cast_right (10/0), TauCeti.SpanDbl.cell_cast_hom (3/0) |
| TauCeti.RoughForm.wedge |  | 35 | 23 | TauCeti.RoughForm.wedgeWith_apply' (21/0), TauCeti.RoughForm.tsupport_wedgeWith_subset_right (4/0), ContinuousAlternatingMap.pairedWedge_smul_wedgePow_of_eq_smul (2/0), ContinuousAlternatingMap.pairedWedge_wedgePow_apply_vecCons_of_forall (2/0) |
| WeierstrassCurve.Affine.genericY |  | 34 | 24 | TauCeti.CoordinatePullback.yCoord_tautologicalPoint (5/0), TauCeti.Isogeny.fieldPullback_algebraMap (5/0), WeierstrassCurve.functionFieldLaurentExpansion_algebraMap (3/0), WeierstrassCurve.Affine.CoordinateRing.variableChangeEquiv_symm_root (3/0) |
| TauCeti.CommHopfAlgCat.quotientSpecι |  | 33 | 26 | CommHopfAlgCat.mkQuotient_surjective (3/0), CommHopfAlgCat.mkQuotient_eq_zero_iff (2/0), TauCeti.SpecialOrthogonal.inclusion_eq_eqToHom_comp_hopfSpec_map (2/0), CommHopfAlgCat.Hom.comp_quotientIsoOfKerOfSurjectiveEq_inv (2/0) |
| TauCeti.localHomologyRestriction |  | 32 | 23 | TopPair.ofSubsetMap_fst (9/0), TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom (5/0), TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom (4/0), TopPair.singularHomologyMap_comp (4/0) |
| WeierstrassCurve.Affine.genericX |  | 32 | 23 | TauCeti.Isogeny.fieldPullback_algebraMap (10/0), TauCeti.CoordinatePullback.xCoord_tautologicalPoint (7/0), WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap (6/0), TauCeti.CoordinatePullback.tautologicalPoint_ne_zero (5/0) |

## Consumers

| family | roadmap | strong | inherited | weak | by gap (strong/inherited/weak) | strong sites (evidence) |
| --- | --- | --- | --- | --- | --- | --- |
| TauCeti.DGHom | DGAInfinity | 7 | 5 | 13 | comp–id 7/5/13 | homMk_edgeMk_eq_of_homOf_eq (below: dgComp_dgId; unfold: dgCompZero_def; lemmas); leftMappingSpaceEdge (below: dgComp_dgId; unfold: dgCompZero_def; lemmas) |
| TauCeti.DGNatTrans | DGAInfinity | 1 | 1 | 2 | comp–id 1/1/2 | isoOfComponents (ext: ext_dgApp; lemmas) |
| TauCeti.HolderSpace | AdicSpaces | 1 | 0 | 8 | unit–map 1/0/0, map–act.id 0/0/9 | paramFixedPointMap_eq (ext: ext; below: const_apply; lemmas) |
| TauCeti.RelationalConfiguration | DenseGraphLimits | 1 | 0 | 8 | map–act.comp 1/0/3, map–act.id 0/0/9 | windowAtomLaw_eq_of_le (below: map_comp; lemmas) |
| TauCeti.AlgebraicGeometry.RigidifiedIso | JacobianChallenge | 1 | 0 | 3 | inverse–comp 1/0/3, comp–id 0/0/1, inverse–id 0/0/1 | rigidifiedIso_eq_of_autSubgroup_eq_bot (ext: ext; lemmas) |
| TauCeti.LaxTightTrans | Equipments | 1 | 0 | 1 | comp–id 1/0/1 | category (ext: ext_toPrelax) |
| TauCeti.OplaxTightTrans | Equipments | 1 | 0 | 0 | comp–id 1/0/0 | category (ext: ext_toPrelax) |
| TauCeti.OrderIdeal | CStarClassification | 1 | 0 | 0 | map–comap 1/0/0 | orderIdealCongr (ext: ext; lemmas) |
| TauCeti.PointRepresentationCat.Hom | ReductiveGroups | 1 | 0 | 0 | comp–id 1/0/0 | category (ext: ext; lemmas) |
| TauCeti.PrelaxTightTrans | Equipments | 1 | 0 | 0 | comp–id 1/0/0 | category (ext: ext) |
| TauCeti.SmoothEmbedding | GeometricTopology | 0 | 0 | 19 | tensor×–id 0/0/9, map–act.id 0/0/3, comap–act.id 0/0/7 |  |
| TauCeti.HomogeneousSymbol | PseudodifferentialOperators | 0 | 0 | 11 | comap–act.id 0/0/11 |  |
| TauCeti.Deformation.FramedLift | ReductiveGroups | 0 | 0 | 7 | map–act.id 0/0/7 |  |
| TauCeti.LambdaMetric | FreeGroupsAndLimitGroups | 0 | 0 | 7 | comap–act.comp 0/0/1, comap–act.id 0/0/7 |  |
| TauCeti.ParametrizedCocycle | DGAInfinity | 0 | 0 | 6 | inverse–comp 0/0/6 |  |
| TauCeti.StagedPartial | ComputabilityTheory | 0 | 0 | 5 | map–act.comp 0/0/4, map–act.id 0/0/3, comap–act.comp 0/0/1, comap–act.id 0/0/2, map–comap 0/0/1 |  |
| TauCeti.ArithmeticFamily | ArithmeticStatisticsPartI | 0 | 0 | 4 | comap–act.id 0/0/4 |  |
| TauCeti.CrossedSystem | RepresentationTheory | 0 | 0 | 4 | comap–act.id 0/0/4 |  |
| TauCeti.FiberHomotopyEquiv |  | 0 | 0 | 4 | inverse–comp 0/0/4 |  |
| TauCeti.FiniteMeasuredSets | BochnerSpaces | 0 | 0 | 4 | comap–act.comp 0/0/2, comap–act.id 0/0/2 |  |

## Pattern: action

| definition | laws stated | not stated |
| --- | --- | --- |
| AbsoluteValue.nonarchRpow | composition: AbsoluteValue.nonarchRpow_nonarchRpow; identity: AbsoluteValue.nonarchRpow_one |  |
| BialgHom.conjCocharacter | composition: BialgHom.conjCocharacter_conjCocharacter; identity: BialgHom.conjCocharacter_one |  |
| BialgHom.powCocharacter | composition: BialgHom.powCocharacter_powCocharacter; identity: BialgHom.powCocharacter_one |  |
| BoundedContinuousFunction.dilate | composition: BoundedContinuousFunction.dilate_dilate; identity: BoundedContinuousFunction.dilate_one |  |
| Bundle.ContMDiffRiemannianMetric.rescale | composition: Bundle.ContMDiffRiemannianMetric.rescale_rescale; identity: Bundle.ContMDiffRiemannianMetric.rescale_one |  |
| Composition.collapse | composition: Composition.collapse_collapse; identity: Composition.collapse_one, Composition.collapse_zero |  |
| ContDiffMapSupportedIn.modulate | composition: ContDiffMapSupportedIn.modulate_modulate; identity: ContDiffMapSupportedIn.modulate_zero |  |
| ContinuousLinearMap.shiftedForm | composition: ContinuousLinearMap.shiftedForm_shiftedForm; identity: ContinuousLinearMap.shiftedForm_zero |  |
| Flow.ClosedOrbit.iterate | composition: Flow.ClosedOrbit.iterate_iterate; identity: Flow.ClosedOrbit.iterate_one |  |
| FormalGroup.rescale | composition: FormalGroup.rescale_rescale; identity: FormalGroup.rescale_one |  |
| GroupExtension.Section.gauge | composition: GroupExtension.Section.gauge_gauge; identity: GroupExtension.Section.gauge_one |  |
| HeckeRing.GL2.heckeSlashSum | composition: HeckeRing.GL2.heckeSlashSum_heckeSlashSum; identity: HeckeRing.GL2.heckeSlashSum_zero |  |
| HeckeRing.GL2.heckeSlashUpperTri | composition: HeckeRing.GL2.heckeSlashUpperTri_heckeSlashUpperTri; identity: HeckeRing.GL2.heckeSlashUpperTri_one, HeckeRing.GL2.heckeSlashUpperTri_zero |  |
| HeckeRing.GL2.twistedHeckeSlashSum | composition: HeckeRing.GL2.twistedHeckeSlashSum_twistedHeckeSlashSum; identity: HeckeRing.GL2.twistedHeckeSlashSum_one, HeckeRing.GL2.twistedHeckeSlashSum_zero |  |
| Ideal.factorialIdempotent | composition: Ideal.factorialIdempotent_factorialIdempotent; identity: Ideal.factorialIdempotent_one, Ideal.factorialIdempotent_zero |  |
| LinearMap.handleSlide | composition: LinearMap.handleSlide_handleSlide; identity: LinearMap.handleSlide_zero |  |
| LinearPMap.posPow | composition: LinearPMap.posPow_posPow; identity: LinearPMap.posPow_one, LinearPMap.posPow_zero |  |
| LinearPMap.subScalar | composition: LinearPMap.subScalar_subScalar; identity: LinearPMap.subScalar_zero |  |
| Matrix.torusMap | composition: Matrix.torusMap_torusMap; identity: Matrix.torusMap_one |  |
| MeasureTheory.Measure.powerBias | composition: MeasureTheory.Measure.powerBias_powerBias; identity: MeasureTheory.Measure.powerBias_zero |  |

## Pattern: curry

| definition | laws stated | not stated |
| --- | --- | --- |
| TauCeti.Diffeology.DSmoothMap.curry | uncurry: TauCeti.Diffeology.DSmoothMap.curry_uncurry, TauCeti.Diffeology.DSmoothMap.uncurry_curry |  |
| ZeroAtInftyContinuousMap.curry | uncurry: ZeroAtInftyContinuousMap.curry_uncurry, ZeroAtInftyContinuousMap.uncurry_curry |  |
| LocallyConstant.curryEquiv |  | uncurry |
| LocallyConstant.curryLinearEquiv |  | uncurry |
| TauCeti.Diffeology.DSmoothMap.curryEquiv |  | uncurry |
| TauCeti.bundleTensorAssocEquiv |  | uncurry |
| ZeroAtInftyContinuousMap.curryEquiv |  | uncurry |

## Pattern: filter

| definition | laws stated | not stated |
| --- | --- | --- |
| TauCeti.GaloisRep.mostFrobenii |  | transitive, eventual equality |
| TauCeti.GaloisRep.mostFrobeniiAt |  | transitive, eventual equality |
| TauCeti.GaloisRep.mostFrobeniiOf |  | transitive, eventual equality |
| TauCeti.Manifold.ae |  | transitive, eventual equality |
| TauCeti.ProjValMeasure.ae |  | transitive, eventual equality |
| TauCeti.addMixingConfigurations |  | transitive, eventual equality |
| TauCeti.finiteRankCutoffFilter |  | transitive, eventual equality |
| TauCeti.leftNhdsRadius |  | transitive, eventual equality |
| TauCeti.mixingConfigurations |  | transitive, eventual equality |
| TauCeti.nontangentialFilter |  | transitive, eventual equality |
| TauCeti.nullChainFilter |  | transitive, eventual equality |
| TauCeti.subdifferentialNhds |  | transitive, eventual equality |
| TwoSidedIdeal.quasicentralApproximateUnit |  | transitive, eventual equality |

## Pattern: functor

| definition | laws stated | not stated |
| --- | --- | --- |
| SSet.InfinityOperad.HomOver.toOperadHom | composition: SSet.InfinityOperad.HomOver.toOperadHom_comp; identity: SSet.InfinityOperad.HomOver.toOperadHom_id |  |
| TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom | composition: TauCeti.AInfinityBimoduleHom.Homotopy.toUngradedHomotopy_compLeft_map, TauCeti.AInfinityBimoduleHom.Homotopy.toUngradedHomotopy_compRight_map, TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_comp; identity: TauCeti.AInfinityBimoduleHom.toUngradedAInfinityBimoduleHom_id |  |
| TauCeti.AInfinityFunctor.inducedHom | composition: TauCeti.AInfinityFunctor.comp_toAInfinityHom, TauCeti.AInfinityFunctor.inducedHom_comp; identity: TauCeti.AInfinityFunctor.inducedHom_id |  |
| TauCeti.AInfinityHom.cobarBarMap | composition: TauCeti.AInfinityAlgebra.cobarBarHomEquiv_comp_right, TauCeti.AInfinityAlgebra.cobarBarHomEquiv_symm_comp_cobarBarMap, TauCeti.AInfinityHom.cobarBarMap_comp; identity: TauCeti.AInfinityHom.cobarBarMap_id |  |
| TauCeti.AInfinityHom.cohomologyStrictHom | composition: TauCeti.AInfinityHom.cohomologyStrictHom_comp; identity: TauCeti.AInfinityHom.IsQuasiIso.cohomologyStrictHomInv_comp_cohomologyStrictHom, TauCeti.AInfinityHom.IsQuasiIso.cohomologyStrictHom_comp_cohomologyStrictHomInv, TauCeti.AInfinityHom.cohomologyStrictHom_id |  |
| TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom | composition: TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_compLeft_map, TauCeti.AInfinityRightModuleHom.Homotopy.toUngradedHomotopy_compRight_map, TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_comp; identity: TauCeti.AInfinityRightModuleHom.toUngradedAInfinityRightModuleHom_id |  |
| TauCeti.AInfinityStrictFunctor.toStrictHom | composition: TauCeti.AInfinityStrictFunctor.toStrictHom_comp; identity: TauCeti.AInfinityStrictFunctor.toStrictHom_id |  |
| TauCeti.AInfinityStrictHom.toAInfinityHom | composition: TauCeti.AInfinityStrictHom.toAInfinityHom_comp; identity: TauCeti.AInfinityStrictHom.toAInfinityHom_id, TauCeti.DGAlgAugmentation.fromEnveloping_comp_toEnveloping |  |
| TauCeti.AInfinityStrictHom.toStrictFunctor | composition: TauCeti.AInfinityStrictHom.toStrictFunctor_comp; identity: TauCeti.AInfinityStrictHom.toStrictFunctor_id |  |
| TauCeti.CStarModuleUnitary.toAdjointableMap | composition: TauCeti.CStarModuleUnitary.toAdjointableMap_trans; identity: TauCeti.CStarModuleUnitary.adjoint_toAdjointableMap_comp_self, TauCeti.CStarModuleUnitary.symm_toAdjointableMap_comp_toAdjointableMap, TauCeti.CStarModuleUnitary.toAdjointableMap_comp_adjoint |  |
| TauCeti.DGAlgHom.toAInfinityStrictUnitalHom | composition: TauCeti.DGAlgHom.toAInfinityStrictUnitalHom_comp; identity: TauCeti.DGAlgHom.toAInfinityStrictUnitalHom_id |  |
| TauCeti.DGAlgHom.toNonUnitalDGAlgHom | composition: TauCeti.DGAlgHom.toNonUnitalDGAlgHom_comp; identity: TauCeti.DGAlgHom.toNonUnitalDGAlgHom_id |  |
| TauCeti.DGNatTrans.dgApp | composition: TauCeti.DGNatTrans.dgApp_comp; identity: TauCeti.DGNatTrans.dgApp_id, TauCeti.dgRepresentableNatTransEquiv_apply_coe, TauCeti.dgYonedaEquiv_apply_coe |  |
| TauCeti.Diffeology.DSmoothEquiv.toDSmoothMap | composition: TauCeti.Diffeology.DSmoothEquiv.toDSmoothMap_trans; identity: TauCeti.Diffeology.DSmoothEquiv.symm_comp_toDSmoothMap, TauCeti.Diffeology.DSmoothEquiv.toDSmoothMap_comp_symm, TauCeti.Diffeology.DSmoothEquiv.toDSmoothMap_ofDSmoothMap |  |
| TauCeti.ImplicitTwoFunctor.ofDoubleFunctor | composition: TauCeti.ImplicitTwoFunctor.ofDoubleFunctor_comp; identity: TauCeti.ImplicitTwoFunctor.ofDoubleFunctor_id |  |
| TauCeti.ImplicitTwoFunctor.toDoubleFunctor | composition: TauCeti.ImplicitTwoFunctor.comp_toDoubleFunctor; identity: TauCeti.ImplicitTwoFunctor.id_toDoubleFunctor |  |
| TauCeti.Isogeny.Hom.formalGroupHom | composition: TauCeti.Isogeny.Hom.formalGroupHom_comp; identity: TauCeti.Isogeny.Hom.formalGroupHom_id |  |
| TauCeti.Isogeny.Hom.ofIsogeny | composition: TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny; identity: TauCeti.Isogeny.Hom.degree_id_sub_ofIsogeny_baseChangeFrobenius_eq_pointCount, TauCeti.Isogeny.Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id, TauCeti.Isogeny.Hom.degree_zsmul_ofIsogeny_baseChangeFrobenius_sub_zsmul_id_eq_frobeniusTrace |  |
| TauCeti.Isogeny.formalGroupHom | composition: TauCeti.Isogeny.formalGroupHom_comp; identity: TauCeti.Isogeny.formalGroupHom_id |  |
| TauCeti.JordanStarEquiv.toJordanStarMap | composition: TauCeti.JordanStarEquiv.toJordanStarMap_trans; identity: TauCeti.JordanStarEquiv.symm_toJordanStarMap_comp, TauCeti.JordanStarEquiv.toJordanStarMap_comp_symm, TauCeti.JordanStarEquiv.toJordanStarMap_refl |  |

## Pattern: graded

| definition | laws stated | not stated |
| --- | --- | --- |
| TauCeti.IsPuncturedSymbol | composition: TauCeti.IsPuncturedSymbol.comp; monotone: TauCeti.IsPuncturedSymbol.mono | identity |
| BesselPotentialSpace.IsSmoothFamilyAt | monotone: BesselPotentialSpace.IsSmoothFamilyAt.mono | composition, identity |
| TauCeti.ConvexAlong | monotone: TauCeti.ConvexAlong.mono | composition, identity |
| TauCeti.ConvexAlongGeodesics | monotone: TauCeti.ConvexAlongGeodesics.mono | composition, identity |
| TauCeti.GeodesicallyConvex | monotone: TauCeti.GeodesicallyConvex.mono | composition, identity |
| TauCeti.HardSphere.IsContactMatching | composition: TauCeti.HardSphere.IsContactMatching.comp | identity, monotone |
| TauCeti.HasNoSmallRelations | monotone: TauCeti.HasNoSmallRelations.mono | composition, identity |
| TauCeti.HasOscillatoryDecay | monotone: TauCeti.HasOscillatoryDecay.mono | composition, identity |
| TauCeti.HasOscillatoryDecayAt | monotone: TauCeti.HasOscillatoryDecayAt.mono | composition, identity |
| TauCeti.IsBandLimited | monotone: TauCeti.IsBandLimited.mono | composition, identity |
| TauCeti.IsCondPosDef | monotone: TauCeti.IsCondPosDef.mono | composition, identity |
| TauCeti.IsCondPosSemidef | monotone: TauCeti.IsCondPosSemidef.mono | composition, identity |
| TauCeti.IsDualRadiusVector | monotone: TauCeti.IsDualRadiusVector.mono | composition, identity |
| TauCeti.IsGenericTriangulineParameter | composition: TauCeti.IsGenericTriangulineParameter.comp | identity, monotone |
| TauCeti.IsGevrey | monotone: TauCeti.IsGevrey.mono | composition, identity |
| TauCeti.IsGlobalSymbol | monotone: TauCeti.IsGlobalSymbol.mono | composition, identity |
| TauCeti.IsNavierStokesMildSolution | monotone: TauCeti.IsNavierStokesMildSolution.mono | composition, identity |
| TauCeti.IsNavierStokesMildSolutionAE | monotone: TauCeti.IsNavierStokesMildSolutionAE.mono | composition, identity |
| TauCeti.IsNet | monotone: TauCeti.IsNet.mono | composition, identity |
| TauCeti.IsOrderedRegularTriangulineParameter | composition: TauCeti.IsOrderedRegularTriangulineParameter.comp | identity, monotone |

## Pattern: pairing

| definition | laws stated | not stated |
| --- | --- | --- |
| Bundle.ContinuousRiemannianMetric.l2Pairing | additive: Bundle.ContinuousRiemannianMetric.l2Pairing_add_left, Bundle.ContinuousRiemannianMetric.l2Pairing_add_right; homogeneous: Bundle.ContinuousRiemannianMetric.l2Pairing_smul_left, Bundle.ContinuousRiemannianMetric.l2Pairing_smul_right; symmetric: Bundle.ContinuousRiemannianMetric.l2Pairing_comm |  |
| TauCeti.OrthogonalPolynomials.pairing | additive: TauCeti.OrthogonalPolynomials.pairing_add_left, TauCeti.OrthogonalPolynomials.pairing_add_right; homogeneous: TauCeti.OrthogonalPolynomials.pairing_smul_left, TauCeti.OrthogonalPolynomials.pairing_smul_right; symmetric: TauCeti.OrthogonalPolynomials.pairing_comm |  |
| TauCeti.stabilizerWeightedPairing | additive: TauCeti.stabilizerWeightedPairing_add_left; homogeneous: TauCeti.stabilizerWeightedPairing_smul_left; symmetric: TauCeti.stabilizerWeightedPairing_comm |  |
| TauCeti.stochasticForm | additive: TauCeti.stochasticForm_add_left, TauCeti.stochasticForm_add_right; homogeneous: TauCeti.stochasticForm_smul_left, TauCeti.stochasticForm_smul_right; symmetric: TauCeti.stochasticForm_comm |  |
| ContinuousAlternatingMap.hermitianForm | additive: ContinuousAlternatingMap.hermitianForm_add, ContinuousAlternatingMap.hermitianForm_add_left, ContinuousAlternatingMap.hermitianForm_add_right; homogeneous: ContinuousAlternatingMap.hermitianForm_smul, ContinuousAlternatingMap.hermitianForm_smul_left, ContinuousAlternatingMap.hermitianForm_smul_right | symmetric |
| TauCeti.SymplecticForm.complexAssociatedForm | additive: TauCeti.SymplecticForm.complexAssociatedForm_add_left, TauCeti.SymplecticForm.complexAssociatedForm_add_right; homogeneous: TauCeti.SymplecticForm.complexAssociatedForm_smul_right | symmetric |
| TauCeti.leviBlockForm | additive: TauCeti.leviBlockForm_add; homogeneous: TauCeti.leviBlockForm_smul | symmetric |
| TauCeti.positiveDefiniteKernelFinsuppForm | additive: TauCeti.positiveDefiniteKernelFinsuppForm_add_left, TauCeti.positiveDefiniteKernelFinsuppForm_add_right; homogeneous: TauCeti.positiveDefiniteKernelFinsuppForm_smul_left, TauCeti.positiveDefiniteKernelFinsuppForm_smul_right | symmetric |
| TauCeti.twoFormHermitianForm | additive: TauCeti.twoFormHermitianForm_add; homogeneous: TauCeti.twoFormHermitianForm_smul | symmetric |
| Bundle.ContMDiffRiemannianMetric.scalarSchrodingerForm | homogeneous: Bundle.ContMDiffRiemannianMetric.scalarSchrodingerForm_smul | additive, symmetric |
| IsLocalFrameOn.connectionForm | symmetric: IsLocalFrameOn.connectionForm_swap | additive, homogeneous |
| TauCeti.AlgebraicGeometry.LineBundleClass.pairing | symmetric: TauCeti.AlgebraicGeometry.LineBundleClass.pairing_comm | additive, homogeneous |
| TauCeti.CurveSheafClass.eulerForm | additive: TauCeti.CurveSheafClass.eulerForm_add_left, TauCeti.CurveSheafClass.eulerForm_add_right | homogeneous, symmetric |
| TauCeti.GMAData.pairing | symmetric: TauCeti.GMAData.pairing_comm | additive, homogeneous |
| TauCeti.SymplecticForm.crossingForm | homogeneous: TauCeti.SymplecticForm.crossingForm_smul | additive, symmetric |
| TauCeti.SymplecticForm.lagrangianCrossingForm | homogeneous: TauCeti.SymplecticForm.lagrangianCrossingForm_smul | additive, symmetric |
| TauCeti.Toric.WeightedPlane.symplecticForm | homogeneous: TauCeti.Toric.WeightedPlane.symplecticForm_smul | additive, symmetric |
| TauCeti.TwistedPairing.ofExactPairing | symmetric: TauCeti.TwistedPairing.ofExactPairing_swap | additive, homogeneous |
| TauCeti.ddbarHermitianForm | additive: TauCeti.ddbarHermitianForm_add | homogeneous, symmetric |
| AddCircle.wedgeTimeForm |  | additive, homogeneous, symmetric |

## Pattern: ternary

| definition | laws stated | not stated |
| --- | --- | --- |
| Graph.IsVertexSetSeparator | symmetry: Graph.IsVertexSetSeparator.symm; monotone: Graph.IsVertexSetSeparator.mono, Graph.IsVertexSetSeparator.of_le |  |
| SimpleGraph.IsVertexSetSeparator | symmetry: SimpleGraph.IsVertexSetSeparator.symm; monotone: SimpleGraph.IsVertexSetSeparator.mono |  |
| TauCeti.GraphicalModel.CondIndep | symmetry: TauCeti.GraphicalModel.CondIndep.symm; monotone: TauCeti.GraphicalModel.CondIndep.mono_left, TauCeti.GraphicalModel.CondIndep.mono_right |  |

## Pattern: universal

| definition | laws stated | not stated |
| --- | --- | --- |
| Algebra.GrothendieckAddGroup.liftRingHom | unit: Algebra.GrothendieckAddGroup.liftRingHom_apply_of; uniqueness: Algebra.GrothendieckAddGroup.ringHom_ext |  |
| MonoidHom.CentralCover.desc | unit: MonoidHom.CentralCover.desc_comp_mk, MonoidHom.CentralCover.desc_mk; uniqueness: MonoidHom.CentralCover.hom_ext |  |
| TauCeti.AbelianK0.lift | unit: TauCeti.AbelianK0.lift_symm_apply_obj, TauCeti.AbelianK0.lift_unique, TauCeti.AbelianK0.lift_of; uniqueness: TauCeti.AbelianK0.hom_ext |  |
| TauCeti.Algebra.FrameAlgebra.lift | unit: TauCeti.Algebra.FrameAlgebra.lift_mk; uniqueness: TauCeti.Algebra.FrameAlgebra.algHom_ext |  |
| TauCeti.AlgebraModification.lift | unit: TauCeti.AlgebraModification.lift_mk; uniqueness: TauCeti.AlgebraModification.algHom_ext |  |
| TauCeti.BrauerAlgebra.lift | unit: TauCeti.BrauerAlgebra.lift_of; uniqueness: TauCeti.BrauerAlgebra.algHom_ext |  |
| TauCeti.CalkinAlgebra.lift | unit: TauCeti.CalkinAlgebra.lift_mk, TauCeti.CalkinAlgebra.lift_comp_mk; uniqueness: TauCeti.CalkinAlgebra.algHom_ext |  |
| TauCeti.CircleAlgebra.lift | unit: TauCeti.CircleAlgebra.lift_c, TauCeti.CircleAlgebra.lift_mk, TauCeti.CircleAlgebra.lift_b; uniqueness: TauCeti.CircleAlgebra.hom_ext |  |
| TauCeti.Coinvariants.lift | unit: TauCeti.Coinvariants.lift_mk, TauCeti.Coinvariants.lift_comp_mk; uniqueness: TauCeti.Coinvariants.hom_ext |  |
| TauCeti.ColimitPerfection.lift | unit: TauCeti.ColimitPerfection.lift_comp_of_self, TauCeti.ColimitPerfection.lift_mk_pow_pow, TauCeti.ColimitPerfection.lift_comp_of; uniqueness: TauCeti.ColimitPerfection.hom_ext |  |
| TauCeti.ConnectedSum.lift | unit: TauCeti.ConnectedSum.lift_comp_mk; uniqueness: TauCeti.ConnectedSum.hom_ext |  |
| TauCeti.CrossedModule.H0.lift | unit: TauCeti.CrossedModule.H0.lift_unique, TauCeti.CrossedModule.H0.lift_mk; uniqueness: TauCeti.CrossedModule.H0.hom_ext |  |
| TauCeti.CrossedModule.H0.liftHom | unit: TauCeti.CrossedModule.H0.liftHom_mk; uniqueness: TauCeti.CrossedModule.H0.hom_ext |  |
| TauCeti.Dagger.RationalLocalization.lift | unit: TauCeti.Dagger.RationalLocalization.lift_comp_of, TauCeti.Dagger.RationalLocalization.lift_of, TauCeti.Dagger.RationalLocalization.lift_unique; uniqueness: TauCeti.Dagger.RationalLocalization.algHom_ext |  |
| TauCeti.DieudonneRing.lift | unit: TauCeti.DieudonneRing.lift_comp_C, TauCeti.DieudonneRing.lift_C; uniqueness: TauCeti.DieudonneRing.ringHom_ext |  |
| TauCeti.Divisor.SClassGroup.lift | unit: TauCeti.Divisor.SClassGroup.lift_mk, TauCeti.Divisor.SClassGroup.lift_comp_mk; uniqueness: TauCeti.Divisor.SClassGroup.hom_ext |  |
| TauCeti.ExactK0.lift | unit: TauCeti.ExactK0.lift_symm_apply_obj, TauCeti.ExactK0.lift_unique, TauCeti.ExactK0.lift_of; uniqueness: TauCeti.ExactK0.hom_ext, TauCeti.ExactK0.ringHom_ext |  |
| TauCeti.ExactK0.liftRingHom | unit: TauCeti.ExactK0.liftRingHom_of; uniqueness: TauCeti.ExactK0.hom_ext, TauCeti.ExactK0.ringHom_ext |  |
| TauCeti.GroupScheme.MumfordQuotient.lift | unit: TauCeti.GroupScheme.MumfordQuotient.lift_mk, TauCeti.GroupScheme.MumfordQuotient.lift_comp_mk; uniqueness: TauCeti.GroupScheme.MumfordQuotient.hom_ext |  |
| TauCeti.HomotopyClassGroup.lift | unit: TauCeti.HomotopyClassGroup.lift_mk; uniqueness: TauCeti.HomotopyClassGroup.hom_ext |  |

## Name signatures

| namespace | signature | absent |
| --- | --- | --- |
| AbstractSimplicialComplex.StandardSimplex | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.AInfinityAlgebra | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.ContinuationSystem | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.CrossedSystem | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.EvenSpectralTriple.RealStructure | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.ExceptionalArrangement | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.FactorSet | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.Huber.PairOfDefinition | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.LSCategoricalCover | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.OrderIdeal | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.SpectralTriple.RealStructure | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.StagedPartial | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.TopologicalGroupExtension | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.ValuationSpectrum.PresentationIndex | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_sup |
| Order.PFilter | map and comap | comap_comp, comap_iInf, comap_id, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_le_iff_le_comap, map_sup |
| TauCeti.BasedChart | map and comap | comap_comp, comap_iInf, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.CStarAction.CovariantMultiplierHom | map and comap | comap_iInf, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_id, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.CrossedCocycle | map and comap | comap_comp, comap_iInf, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.NonabelianCechH1 | map and comap | comap_comp, comap_iInf, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_le_iff_le_comap, map_mono, map_sup |
| TauCeti.NovikovSeries | map and comap | comap_comp, comap_iInf, comap_inf, comap_mono, comap_top, gc_map_comap, le_comap_map, map_bot, map_comap_le, map_comp, map_iSup, map_le_iff_le_comap, map_mono, map_sup |

## Existing instances

| family | class: declaration |
| --- | --- |
| AddMonoidHom.QuotientGroupoid | CategoryTheory.Functor: AddMonoidHom.QuotientGroupoid.functor; CategoryTheory.Functor: _private.TauCeti.CategoryTheory.Sites.Descent.TwoTermComplex.Basic.0.CategoryTheory.Pseudofunctor.mapApp |
| CategoryTheory.ActionCategory | CategoryTheory.Functor: AddMonoidHom.QuotientGroupoid.map; CategoryTheory.Functor: CategoryTheory.ActionCategory.inclusion; CategoryTheory.Functor: CategoryTheory.ActionCategory.restrict |
| CategoryTheory.Functor | CategoryTheory.Functor: TauCeti.SimplexCategory.BotPreserving.ordinalSum; CategoryTheory.Functor: TauCeti.SimplexCategory.TopPreserving.ordinalSum; GaloisConnection: _private.TauCeti.AlgebraicTopology.SimplexCategory.EndpointPreserving.Gluing.Duality.0.TauCeti.SimplexCategory.EndpointGluing.galoisConnection_intervalBot_ordinalSum |
| CategoryTheory.Functor.OfCubeEdges | CategoryTheory.Functor: CategoryTheory.Functor.ofCubeEdges |
| CategoryTheory.GrothendieckTopology.pseudofunctorOver.GlueSection | CategoryTheory.Functor: CategoryTheory.GrothendieckTopology.pseudofunctorOver.gluePresheaf; CategoryTheory.Functor: CategoryTheory.GrothendieckTopology.pseudofunctorOver.gluePresheafFunctor |
| CategoryTheory.HalfBraiding | CategoryTheory.Functor: CategoryTheory.Functor.RelativeCenter.ofCenter |
| CategoryTheory.IsEquivalenceRelation | ClosureOperator: TauCeti.DescentDatum.saturation |
| CategoryTheory.Limits.FiberwiseLimit | CategoryTheory.Functor: CategoryTheory.Limits.fiberwiseLimit |
| CategoryTheory.ModObj.actionQuotient.Lift | CategoryTheory.Functor: CategoryTheory.ModObj.actionQuotient.liftPresheaf |
| CategoryTheory.Pseudofunctor.Neutralization | CategoryTheory.Functor: CategoryTheory.Pseudofunctor.Neutralization.pullbackFunctor |
| CategoryTheory.Sheaf.Torsor | CategoryTheory.Functor: CategoryTheory.Sheaf.Torsor.LiftingFiber.restrict; CategoryTheory.Functor: CategoryTheory.Sheaf.Torsor.mapFunctor |
| CategoryTheory.SimplicialObject.geometricRealization | CategoryTheory.Functor: CategoryTheory.SimplicialObject.geometricRealizationFunctor |
| CategoryTheory.Span | CategoryTheory.Functor: CategoryTheory.Span.mapFunctor |
| CochainComplex.SimplexChainMap | CategoryTheory.Functor: CochainComplex.simplexChainMapsFunctor |
| CochainComplex.kFlatResolution | CategoryTheory.Functor: CochainComplex.kFlatResolutionFunctor |
| CommAlgCat | CategoryTheory.Adjunction: CommAlgCat.extendRestrictScalarsAdj; CategoryTheory.Functor: CommAlgCat.restrictScalars; CategoryTheory.Functor: RingHom.hodgePairRestrictScalars |
| ContMDiffMonoidMorphism | CategoryTheory.Category: TauCeti.LieGroupCat.instCategory |
| Derivation.GaugeGroupoid | CategoryTheory.Functor: TauCeti.HopfAlgebra.gaugeGroupoidFunctor |
| FirstOrder.Language.Fragment | GaloisConnection: FirstOrder.Language.Fragment.gc_map_comap |
| HomologicalComplex₂.totalProduct | CategoryTheory.Functor: HomologicalComplex₂.totalProductFunctor |

## Operators

| operator | theorems | nucleus laws stated (theorems) | not stated |
| --- | --- | --- | --- |
| TauCeti.closureOnCompacts | 14 | monotone (1), inflationary (1), idempotent (1), meets (1) |  |
| Submodule.closureOnCompacts | 6 | monotone (1), inflationary (1), idempotent (1) | meets |
| TauCeti.LocallyAnalytic | 294 | monotone (2), meets (3) | inflationary, idempotent |
| TauCeti.FiniteBundleAtlas.localizedImage | 9 | meets (1) | monotone, inflationary, idempotent |
| TauCeti.LocallyFiniteMeasure | 29 |  | monotone, inflationary, idempotent, meets |
| Module.End.locallyUnipotentLog | 16 |  | monotone, inflationary, idempotent, meets |
| CochainComplex.localizedDecalage | 13 |  | monotone, inflationary, idempotent, meets |
| Finset.closureFinset | 3 |  | monotone, inflationary, idempotent, meets |

## Restriction and gluing

| family | restriction | locality theorems | gluing theorems |
| --- | --- | --- | --- |
| Geometry.SimplicialComplex 𝕜 E | Geometry.SimplicialComplex.restrict | Geometry.SimplicialComplex.isSubdivision_of_cells | Geometry.SimplicialComplex.exists_extension_of_intrinsicFrontier_subset_space, Geometry.SimplicialComplex.exists_subdivision_extending, _private.TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.0.Geometry.SimplicialComplex.exists_subdivision_lt_succ |
| AlgebraicGeometry.Scheme.ConstructibleStratification | AlgebraicGeometry.Scheme.ConstructibleStratification.restrict |  |  |
| Bundle.ContMDiffRiemannianMetric | Bundle.ContMDiffRiemannianMetric.ofLE |  |  |
| CategoryTheory.SpectralSequence.Convergence | CategoryTheory.SpectralSequence.Convergence.restrict |  |  |
| CategoryTheory.SpectralSequence.StrongConvergence | CategoryTheory.SpectralSequence.StrongConvergence.restrict |  |  |
| CategoryTheory.SpectralSequence.WeakConvergence | CategoryTheory.SpectralSequence.WeakConvergence.restrict |  |  |
| ContinuousMap.HomotopyRel | ContinuousMap.HomotopyRel.mono |  |  |
| Geometry.SimplicialComplex 𝕜 E | Geometry.SimplicialComplex.restrictConvexHull |  |  |
| PartialDiffeomorph | PartialDiffeomorph.ofLE |  |  |
| PreAbstractSimplicialComplex ι | PreAbstractSimplicialComplex.closedStar |  |  |
| PreAbstractSimplicialComplex ι | PreAbstractSimplicialComplex.link |  |  |
| TauCeti.AppellHumbertData | TauCeti.AppellHumbertData.restrict |  |  |
| TauCeti.ClosedAnnulusRing R r s | TauCeti.ClosedAnnulusRing.truncFinset |  |  |
| TauCeti.ContMDiffAlmostComplexStructure | TauCeti.ContMDiffAlmostComplexStructure.ofLE |  |  |
| TauCeti.ContMDiffAlmostComplexStructureFamily | TauCeti.ContMDiffAlmostComplexStructureFamily.ofLE |  |  |
| TauCeti.ConvexTable | TauCeti.ConvexTable.ofLE |  |  |
| TauCeti.DomainDependentHomSection | TauCeti.DomainDependentHomSection.ofLE |  |  |
| TauCeti.FlowHyperbolicSplitting | TauCeti.FlowHyperbolicSplitting.restrict |  |  |
| TauCeti.Forcing.FinitePartialFunction β | TauCeti.Forcing.FinitePartialFunction.restrict |  |  |
| TauCeti.GTree.QH | TauCeti.GTree.QH.ofSubset |  |  |

## Parallel namespaces

| namespace | absent | neighbours |
| --- | --- | --- |
| TauCeti.TypeBSpinCarrier | centralizer_range_weightTorusPoints_eq_comap_diagonalTorus, chevalleyDatum, chevalleyDatumPointsEquiv, chevalleyDatumPointsEquiv_frobenius, chevalleyDatumPointsEquiv_map, chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex, chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex, chevalleyDatumPointsEquiv_symm_frobenius | TauCeti.TypeDSpinCarrier, TauCeti.D4Tripled, TauCeti.E6DoubledMinuscule |
| TauCeti.E7Minuscule | adDerivation_weightTorus_rootVector, baseChangeDefiningIdeal_def, coe_rootSubgroupClosedSubgroup, derivationCompLieHom_weightTorusIntegralCoordinateMap_tangentBasis, derivationComp_rootSubgroup_eq_smul_rootVector, derivationComp_rootSubgroup_injective, generatedCoordinateMap_comp_generatedCoordinateLift_assoc, generatedWeightTorusCoordinateMap_def | TauCeti.E6Minuscule, TauCeti.D4Tripled, TauCeti.E6DoubledMinuscule |
| TauCeti.E6Minuscule | adDerivation_weightTorus_rootVector, baseChangeDefiningIdeal_le_commonKernel, coe_latticeBasis, coe_rootSubgroupPoints_eq_one_add_smul, generatedCoordinateMap_comp_generatedCoordinateLift_assoc, isCartanWeightVector_latticeBasis, isGeometricallyReduced_generatorCoordinateAlgebra, lattice | TauCeti.E7Minuscule, TauCeti.D4Tripled, TauCeti.E6DoubledMinuscule |
| TauCeti.E6DoubledMinuscule | coe_generatedCartanBasis, coordinateMap_comp_rootSubgroupToBaseChangeCoordinateMap, generatedCartanBasis, generatedCartanVector, generatedCartanVector_def, groupScheme_hom_ext, groupScheme_hom_ext_iff, linearIndependent_generatedCartanVector | TauCeti.D4Tripled, TauCeti.TypeDSpinCarrier, TauCeti.E6Minuscule |
| TauCeti.TypeDSpinCarrier | baseChangeDefiningIdeal_eq_kostantGeneratedGeneralLinearBaseChangeIdeal, chevalleyDatumPointsEquiv_rootSubgroupPoints_neg_simpleIndex, chevalleyDatum_rootSubgroup_neg_simpleIndex_comp_eqToHom_groupScheme, eqToHom_chevalleyDatum_groupScheme_comp_carrierι, isSerreSystem, loweringMatrix, loweringMatrix_apply, mulVec_mem | TauCeti.TypeBSpinCarrier, TauCeti.D4Tripled, TauCeti.E6DoubledMinuscule |
| TauCeti.D4Tripled.Generated.Positive | carrierDefiningIdeal, carrierDefiningIdeal_toIdeal_le_ker_generatedCoordinateLift, coordinateHopfAlgebraBaseChangeMap_eq_iso_hom, generatedCoordinateMap_comp_restriction, generatedCoordinateMap_comp_restriction_assoc, generatedDefiningIdeal_le, isBorelCandidate_carrierDefiningIdeal, kerOfSurjective_restriction | TauCeti.E6DoubledMinuscule.Generated.Positive, TauCeti.TypeBSpinCarrier.Generated.Positive, TauCeti.E7Minuscule.Generated.Positive |
| TauCeti.GeneralLinear.UpperTriangular | baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom, baseChangeMap_coordinateMap_comp_coordinateHopfAlgebraBaseChangeIso_hom_assoc, coordinateHopfAlgebraBaseChangeIso, coordinateHopfAlgebraBaseChangeIso_hom_tmul_coordinateMap, coordinateMap_comp_rootSubgroupCoordinateMap_assoc, definingHopfIdeal_def, definingHopfIdeal_toIdeal_fg, diagonalTorusCoordinateMap_surjective | TauCeti.Symplectic.IsotropicFlag, TauCeti.SpecialLinear.UpperTriangular, TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular |
| TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular | definingHopfIdeal_le_splitMaximalTorus_definingIdeal, definingHopfIdeal_toIdeal, geometricallySolvablePointsCommHopfAlgProperty_coordinateHopfAlgebra, isBorelCandidate_definingHopfIdeal, isBorelOverAlgClosed_definingHopfIdeal, isBorelOver_definingHopfIdeal, isBorel_definingHopfIdeal, mem_definingPointsSubgroup_iff | TauCeti.Symplectic.IsotropicFlag, TauCeti.SpecialLinear.UpperTriangular, TauCeti.GeneralLinear.UpperTriangular |
| TauCeti.D4Tripled | chevalleyDatum_basis, chevalleyDatum_dim, coe_rootSubgroupPoints_eq_one_add_smul, eq_augmentation_generated_of_isNormal_of_smoothUnipotent, groupScheme_hom_ext, groupScheme_hom_ext_iff, isGeometricallyReduced_generatorCoordinateAlgebra, rootSubgroupCoordinateMap_surjective | TauCeti.E6DoubledMinuscule, TauCeti.TypeDSpinCarrier, TauCeti.E6Minuscule |
| TauCeti.E6Minuscule.Generated.Positive | coordinateHopfAlgebraBaseChangeMap, coordinateHopfAlgebraBaseChangeMap_eq_iso_hom, coordinateHopfAlgebraBaseChangeMap_surjective, coordinateHopfAlgebraBaseChangeMap_unique, isUpperUnitriangular_reindexGL_rootSubgroupPoints_inl, kerOfSurjective_restriction, weightOrderEquiv | TauCeti.E7Minuscule.Generated.Positive, TauCeti.E6DoubledMinuscule.Generated.Positive, TauCeti.TypeBSpinCarrier.Generated.Positive |
| TauCeti.TypeDDiagramLieIndex | FixedPoints, Group, isCharacterMap_steinberg, steinberg, steinberg_def, steinberg_simpleRootSubgroup, weightTorus_apply | TauCeti.TypeBLieIndex, TauCeti.TypeTwistedE6LieIndex, TauCeti.TypeTrialityD4LieIndex |
| Distribution.IsLocallyMemLittleBesovAt | iteratedLineDerivOp, lineDerivOp, of_forall_mem_differentialOperators, of_mem_differentialOperators, of_sum_smul_smulLeftCLM_iteratedLineDerivOp, sum_smul_smulLeftCLM_iteratedLineDerivOp | Distribution.IsLocallyMemBesovAt, Distribution.IsLocallySobolevAt, Distribution.IsMicrolocallySobolevAt |
| TauCeti.SpecialLinear.UpperTriangular | diagonalTorus_comp_inclusion, diagonalTorus_comp_inclusion_assoc, groupScheme, inclusion, rootSubgroup_comp_inclusion, rootSubgroup_def | TauCeti.Symplectic.IsotropicFlag, TauCeti.GeneralLinear.UpperTriangular, TauCeti.AntidiagonalSpecialOrthogonal.UpperTriangular |
| TauCeti.TitsLieIndex | coe_primeFrobenius_apply, exists_eq_of, frobenius_eq_primeFrobenius_pow, primeFrobenius, primeFrobenius_def, primeFrobenius_simpleRootSubgroup | TauCeti.ReeF4LieIndex, TauCeti.TypeTrialityD4LieIndex, TauCeti.ReeG2LieIndex |
| TauCeti.TypeBLieIndex | diagramPerm_toGraphTwistedIndex, dynkinType_eq, exists_eq_of, of, rootGeneratorWeight_eq_root_simpleIndex, steinberg_weightTorus | TauCeti.TypeCLieIndex, TauCeti.TypeDDiagramLieIndex, TauCeti.TypeTwistedE6LieIndex |
| TauCeti.DblCatLax | forget, forget_map, forget_mapFunctor, forget_map₂, forget_obj | TauCeti.DblCatOplax, TauCeti.EquipCatLax, TauCeti.EquipCatOplax |
| TauCeti.DblCatOplax | forget, forget_map, forget_mapFunctor, forget_map₂, forget_obj | TauCeti.DblCatLax, TauCeti.EquipCatLax, TauCeti.EquipCatOplax |
| TauCeti.E7Minuscule.Generated.Positive | isUpperUnitriangular_reindexGL_rootSubgroupPoints_inl, map_baseChangeHopfIdeal_carrierDefiningIdeal, map_baseChangeHopfIdeal_definingIdeal, map_baseChangeHopfIdeal_definingIdeal_le, weightOrderEquiv | TauCeti.E6Minuscule.Generated.Positive, TauCeti.E6DoubledMinuscule.Generated.Positive, TauCeti.TypeDSpinCarrier.Generated.Positive |
| TauCeti.IsGradedExtBounded | of_shortExact₂, of_shortExact₂', of_shortExact₃', shiftObj, shiftObjTarget | TauCeti.IsGradedExtInternallyFinite, TauCeti.IsGradedExtBoundedBy, TauCeti.IsGradedEulerAdmissible |
| TauCeti.BasedUnorientedGaussCode | mirror_reverse, reverse, reverse_relabel, reverse_reverse | TauCeti.OrientedGaussCode, TauCeti.FramedOrientedGaussCode, TauCeti.FramedOrientedPDCode |

## Equal statements under different names

| names |
| --- |
| ProbabilityTheory.factTwoPiPosUniformCircle, TauCeti.BottSamelson.factTwoPiPos, TauCeti.CotangentBundle.polarCovectorTwoPiPos, TauCeti.Examples.SphereRotation.factTwoPiPos |
| TauCeti.AlmostComplexStructure.finiteDimensionalKahlerHalfSpinors, TauCeti.AlmostComplexStructure.finiteDimensional_of_finrank_eq_four, TauCeti.Examples.LargeParameter.finiteDimensional_of_finrank_four, TauCeti.OrthonormalFrameBundle.finiteDimensionalCanonicalSpinorModel |
| Graph.EarKind.ofNat_ctorIdx, SimpleGraph.EarKind.ofNat_ctorIdx, TauCeti.DiscreteSeries.CenterKind.ofNat_ctorIdx, TauCeti.Floer.PSSPlane.ofNat_ctorIdx |
| Polynomial.fact_prime_seven_dihedral, TauCeti.Examples.RepresentationTheory.BrauerNesbitt.fact_prime_seven, TauCeti.Montgomery.detectionPrimeSeven, TauCeti.Montgomery.fibresPrimeSeven |
| Padic.factPrimeFive, TauCeti.Montgomery.detectionPrimeFive, TauCeti.Montgomery.ladderDetectionPrimeFive, TauCeti.Montgomery.stageTwoPrimeFive |
| TauCeti.BitPrinter.LoopArg.ofNat_ctorIdx, TauCeti.BitString.PairDecoder.Phase.ofNat_ctorIdx, TauCeti.GLSymplecticFin.ShortRootFamily.ofNat_ctorIdx, TauCeti.GaugeChart.Shape.ofNat_ctorIdx |
| TauCeti.AlgorithmicDifferentiation.ElementalKind.ofNat_ctorIdx, TauCeti.DyadicMarkedCase.ofNat_ctorIdx, TauCeti.FourComponentSphereComponent.ofNat_ctorIdx, TauCeti.JacobiLetter.ofNat_ctorIdx |
| TauCeti.Coop.ext, TauCeti.CospanDbl.ext, TauCeti.LooseOp.ext, TauCeti.SpanDbl.ext |
| TauCeti.CayleyDickson.add_fst, TauCeti.CayleyDickson.sub_fst, TauCeti.Complexification.add_re, TauCeti.Complexification.sub_re |
| TauCeti.CayleyDickson.add_snd, TauCeti.CayleyDickson.sub_snd, TauCeti.Complexification.add_im, TauCeti.Complexification.sub_im |
| Subgroup.finiteDimensionalCompleteSpaceLinearLieAlgebra, TauCeti.Lie.finiteDimensionalCompleteSpaceEmbeddedTangent, TauCeti.Lie.finiteDimensionalCompleteSpaceSubgroupUnits |
| TauCeti.BitPrinter.LoopArg.enumList_getElem?_ctorIdx_eq, TauCeti.BitString.PairDecoder.Phase.enumList_getElem?_ctorIdx_eq, TauCeti.TwoCapSphereComponent.enumList_getElem?_ctorIdx_eq |
| TauCeti.BitPrinter.LoopArg.enumList_nodup, TauCeti.BitString.PairDecoder.Phase.enumList_nodup, TauCeti.TwoCapSphereComponent.enumList_nodup |
| TauCeti.BraidExponent.ext, TauCeti.FiniteBijection.ext, TauCeti.TLDiagCat.ext |
| TauCeti.CayleyDickson.ext, TauCeti.Complexification.ext, TauCeti.Montgomery.Pair.ext |
| TauCeti.CayleyDickson.zero_fst, TauCeti.Complexification.zero_re, TauCeti.Montgomery.Pair.zero_x |
| TauCeti.CayleyDickson.zero_snd, TauCeti.Complexification.zero_im, TauCeti.Montgomery.Pair.zero_z |
| TauCeti.CotangentBundle.lieGroupMinSmoothness, TauCeti.SmoothTwoForm.lieGroupMinSmoothness, TauCeti.lieGroupMinSmoothness |
| TauCeti.Nil.coe_toProdDiffeomorph, TauCeti.SL2Tilde.coe_toProdDiffeomorph, TauCeti.Sol.coe_toProdDiffeomorph |
| TauCeti.Nil.coe_toProdDiffeomorph_symm, TauCeti.SL2Tilde.coe_toProdDiffeomorph_symm, TauCeti.Sol.coe_toProdDiffeomorph_symm |

## Docstring keywords

| namespace | keywords |
| --- | --- |
| TauCeti | restriction 2048, adjoint 1406, category 1120, functor 827, natural in 338, gluing 329 |
| CategoryTheory.Functor | functor 1031, monoidal 188, category 149, natural in 87, sheaf 87, categories 75 |
| TauCeti.AlgebraicGeometry | sheaf 484, functor 135, presheaf 116, sheaves 106, restriction 101, natural in 46 |
| AlgebraicGeometry.Scheme.Modules | sheaf 357, restriction 255, sheaves 138, presheaf 49, natural in 37, site 37 |
| AlgebraicGeometry.Scheme.Hom | sheaf 275, restriction 164, sheaves 99, presheaf 41, natural in 39, site 35 |
| AlgebraicGeometry.Scheme | sheaf 226, site 162, restriction 109, sheaves 81, functor 36, presheaf 35 |
| CategoryTheory.Sheaf | sheaf 274, sheaves 153, restriction 82, presheaf 68, functor 36, category 19 |
| AlgebraicGeometry.Scheme.IdealSheafData | sheaf 398, sheaves 128, restriction 87, monoidal 11, adjunction 4, natural in 3 |
| TauCeti.CategoryTheory | presheaf 181, sheaf 110, natural in 64, category 56, functor 54, restriction 53 |
| TauCeti.SymplecticForm | gluing 280, adjoint 254, restriction 20, stable under 6, natural in 1, functorial 1 |
| TauCeti.ValuationSpectrum | presheaf 175, restriction 132, sheaf 99, localization 39, localisation 34, gluing 24 |
| ContinuousLinearMap | adjoint 307, restriction 108, gluing 26, glue 6, stable under 3, category 1 |
| LinearMap | adjoint 194, restriction 139, localization 53, stable under 10, adjunction 7, natural in 6 |
| SheafOfModules | sheaf 117, sheaves 73, restriction 50, presheaf 31, monoidal 31, natural in 19 |
| TauCeti.SheafOfModules | sheaf 95, sheaves 76, monoidal 49, restriction 34, presheaf 28, functor 19 |
| TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf | sheaf 184, sheaves 100, category 16, functor 15, restriction 12, natural in 8 |
| TauCeti.Topology | sheaf 138, presheaf 64, sheaves 43, functor 24, category 23, natural in 22 |
| TauCeti.DynkinType | glue 163, adjoint 93, restriction 36, natural in 13, stable under 10, gluing 5 |
| CategoryTheory.Equivalence | functor 146, categories 84, monoidal 24, restriction 21, category 9, presheaf 6 |
| CategoryTheory.Adjunction | adjunction 93, adjoint 84, monoidal 34, functor 21, categories 13, restriction 10 |
