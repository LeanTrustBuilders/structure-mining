# Structure probes: TauCeti 7a603b6

Scope `project`; statement facet: signature (fallback: binder roles guessed).

## Ranking

| family | kind | score | gaps | no instance | users |
| --- | --- | --- | --- | --- | --- |
| TauCeti.SmoothEmbedding | shape | 85.25 | copy–tensor×, of_function–id, tensor×–id, map–act.id, comap–act.id, map–comap | False | 77 |
| TauCeti.TopologicalGroupExtension | shape | 77.94 | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap | False | 22 |
| TauCeti.Diffeology.DSmoothEquiv | shape | 62.92 | tensor×–comp, tensor×–id, swap×–tensor×, associator×–tensor× | True | 67 |
| AlgebraicGeometry.Scheme.ConstructibleStratification | shape | 57.17 | map–comap, map–act.comp, map–act.id, comap–act.comp, comap–act.id | False | 11 |
| TauCeti.AInfinityAlgebra | shape | 55.4 | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap | False | 14 |
| TauCeti.KnotCobordism | shape | 52.46 | inverse–comp, map–act.comp, map–act.id, comap–act.comp, comap–act.id | False | 17 |
| TauCeti.Isogeny | shape | 46.92 | inverse–id | True | 357 |
| TauCeti.Huber.PairOfDefinition | shape | 43.02 | map–act.id, comap–act.comp, comap–act.id, map–comap | False | 10 |
| TauCeti.LinearHomotopyEquiv | shape | 37.93 | comp–id, inverse–comp, inverse–id | True | 21 |
| TauCeti.ContinuousRep | shape | 35.08 | map–act.comp, map–act.id | False | 99 |
| TauCeti.CrossedSystem | shape | 34.37 | comap–act.comp, comap–act.id, map–comap | False | 51 |
| TauCeti.HolderSpace | shape | 33.87 | unit–map, map–act.id | False | 69 |
| TauCeti.GradedExactEquiv | shape | 33.82 | comp–id, inverse–comp, inverse–id | True | 9 |
| TauCeti.StagedPartial | shape | 31.7 | map–act.comp, map–act.id, comap–act.comp, comap–act.id, map–comap | False | 7 |
| TauCeti.PairColorSystem | shape | 31.27 | map–act.comp, map–act.id, map–comap | False | 16 |
| TauCeti.Comodule.Hom | shape | 29.48 | projection–pairing, pairing–comp | False | 147 |
| TauCeti.GradedPairEquiv | shape | 28.68 | comp–id, inverse–comp, inverse–id | True | 10 |
| TauCeti.SquareZeroExtension | shape | 28.45 | map–act.comp, map–act.id | False | 42 |
| TauCeti.DGRightModuleCat | shape | 28.04 | comap–act.comp | False | 207 |
| TauCeti.FiberHomotopyEquiv | shape | 27.68 | comp–id, inverse–comp, inverse–id | True | 9 |

## Families by shape

| family | roles | acting |
| --- | --- | --- |
| → | codiagonal: 1, comp: 2, copairing×: 1, copairing⊕: 2, copy: 2, discard: 1, pairing: 1, projection: 1, swap×: 4, swap⊕: 3 |  |
| TauCeti.SmoothEmbedding | comap: 1, copy: 1, id: 1, injection×: 1, injection⊕: 2, map: 1, of_function: 1, tensor×: 1 | → |
| TauCeti.Comodule.Hom | comp: 1, copairing×: 1, id: 1, injection×: 2, map: 1, pairing: 1, projection: 2 | →ₗc[·] |
| TauCeti.Diffeology.DSmoothEquiv | associator×: 1, comp: 1, id: 1, inverse: 1, projection: 2, swap×: 1, tensor×: 1 |  |
| LinearMap | comp: 1, injection×: 1, inverse: 1, map: 1, projection: 2, swap×: 4 | Subalgebra |
| TauCeti.StrictPseudoDoubleFunctor | comp: 1, copy: 1, id: 1, pairing: 1, projection: 2 |  |
| ContMDiffAddMonoidMorphism | comp: 1, id: 1, injection×: 2, projection: 2 |  |
| ContMDiffMonoidMorphism | comp: 1, id: 1, injection×: 2, projection: 2 |  |
| ContinuousLinearMap | inverse: 4, map: 5, projection: 2, swap×: 4 | → |
| Equiv | codiagonal: 1, injection×: 4, injection⊕: 1, swap×: 2 |  |
| Matrix | comap: 3, copairing×: 1, map: 2, of_function: 5 | →, ↪ |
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
| TauCeti.DiagonalizableGroup.groupScheme |  | 59 | 40 | CommHopfAlgCat.hom_ext_of_preimage_unop_eq (6/0), CommHopfAlgCat.preimage_unop_comp_eq_of_hopfSpec_map_comp_eq (6/0), TauCeti.CommHopfAlgCat.isClosedImmersion_eqToHom_comp_hopfSpec_map_iff (5/0), TauCeti.CommHopfAlgCat.hopfSpec_map_comp_quotientSpecι (5/0) |
| TauCeti.GeneralLinear.groupScheme |  | 59 | 44 | TauCeti.CommHopfAlgCat.quotientSpecMapOfLe_comp_quotientSpecι (14/0), TauCeti.CommHopfAlgCat.eqToHom_comp_quotientSpecι (13/0), TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain (10/0), TauCeti.CommHopfAlgCat.isClosedImmersion_hopfSpec_map_comp_eqToHom_iff (6/0) |
| TauCeti.GroupPresentation.relators |  | 59 | 26 | TauCeti.Relator.toWord_mul (52/0), TauCeti.Relator.toWord_gen (52/0), TauCeti.Relator.toWord_pow (52/0), TauCeti.Relator.toWord_inv (48/0) |
| TauCeti.dgCompZero | TauCeti.DGHom | 54 | 25 | TauCeti.DGHomotopyCategory.homOf_comp_eq_homOf_of_dgComp_eq (9/0), TauCeti.dgComp_zero (7/0), TauCeti.dgComp_dgId (7/0), TauCeti.DGTwistedObject.dgDifferential_coneHomOfHomotopy_dgId_zero (3/0) |
| TauCeti.SymplecticForm.floerSobolevOperator |  | 50 | 31 | TauCeti.SymplecticForm.memLp_endModelRotation_and_floerJetCoeff_of_contDiff (17/0), TauCeti.jetOperator_comp_comp_operatorMultiplication_eq_id (15/0), TauCeti.Floer.PSSPlane.memLp_endRotation_and_floerJetCoeff (12/0), TauCeti.SymplecticForm.finiteDimensional_ker_jetOperator_floerConformalJetCoeff (8/0) |
| TauCeti.jacobiGlaisherTau |  | 48 | 8 | TauCeti.nevilleTheta_undef (19/0), TauCeti.nevilleTheta_n_add_mul_nevilleTheta_n_sub (7/0), TauCeti.nevilleTheta_n_zero (5/0), TauCeti.nevilleTheta_n (4/0) |
| TauCeti.perimeter |  | 48 | 33 | TauCeti.variationMeasure_preimage_coe (7/0), TauCeti.weightedVariation_eq_lintegral_variationMeasure (5/0), TauCeti.locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary (4/0), TauCeti.variationMeasure_eq_zero_of_not (3/0) |
| TauCeti.ValuationSpectrum.closedPolydisc |  | 42 | 14 | TauCeti.ValuationSpectrum.taylorHom_mem_powerBoundedSubring (8/0), TauCeti.ValuationSpectrum.mem_rationalSubset_iff (6/0), TauCeti.ValuationSpectrum.mem_spaRationalFamily_iff (6/0), TauCeti.ValuationSpectrum.spaComap_val (5/0) |
| TauCeti.localHomologyMap |  | 39 | 30 | TopPair.ofSubsetMap_fst (10/0), TopPair.singularKronecker_naturality (8/0), TopPair.singularHomologyMap_comp (7/0), TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom (4/0) |
| TauCeti.QuantizedEnvelopingAlgebra.simpleK |  | 38 | 11 | TauCeti.QuantizedEnvelopingAlgebra.k_mul_k (19/0), TauCeti.QuantizedEnvelopingAlgebra.k_zero (19/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_e_mul_k_neg (18/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_f_mul_k_neg (18/0) |
| TauCeti.QuantizedEnvelopingAlgebra.simpleKInv |  | 38 | 11 | TauCeti.QuantizedEnvelopingAlgebra.k_mul_k (20/0), TauCeti.QuantizedEnvelopingAlgebra.k_zero (19/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_e_mul_k_neg (18/0), TauCeti.QuantizedEnvelopingAlgebra.k_mul_f_mul_k_neg (18/0) |
| TauCeti.PrelaxDoubleFunctor.mapGlobular |  | 37 | 13 | TauCeti.PseudoDoubleCategoryStruct.Cell.cast_rfl (18/0), TauCeti.PseudoDoubleCategory.vcomp_cast_left (11/0), TauCeti.PseudoDoubleCategory.vcomp_cast_right (10/0), TauCeti.SpanDbl.cell_cast_hom (3/0) |
| TauCeti.RoughForm.wedge |  | 35 | 23 | TauCeti.RoughForm.wedgeWith_apply' (21/0), TauCeti.RoughForm.tsupport_wedgeWith_subset_right (4/0), ContinuousAlternatingMap.pairedWedge_smul_wedgePow_of_eq_smul (2/0), TauCeti.SmoothForm.coe_wedgeWith (2/0) |
| WeierstrassCurve.Affine.genericY |  | 34 | 24 | TauCeti.CoordinatePullback.yCoord_tautologicalPoint (5/0), TauCeti.Isogeny.fieldPullback_algebraMap (5/0), TauCeti.Place.valuation_infinity (3/0), WeierstrassCurve.Affine.infinityPlace.mk_Y (3/0) |
| TauCeti.CommHopfAlgCat.quotientSpecι |  | 33 | 26 | CommHopfAlgCat.mkQuotient_surjective (3/0), CommHopfAlgCat.Hom.comp_quotientIsoOfKerOfSurjectiveEq_inv (2/0), CommHopfAlgCat.mkQuotient_eq_zero_iff (2/0), TauCeti.SpecialOrthogonal.inclusion_eq_eqToHom_comp_hopfSpec_map (2/0) |
| TauCeti.localHomologyRestriction |  | 32 | 23 | TopPair.ofSubsetMap_fst (9/0), TopPair.singularHomologyMap_comp_uliftIntSingularHomologyIso_hom (5/0), TopPair.singularCubicalHomologyIso_inv_naturality (4/0), TauCeti.LocalCoefficientSystem.twistedHomologyComplRestriction_comp_twistedHomologyConstantIso_hom (4/0) |
| WeierstrassCurve.Affine.genericX |  | 32 | 23 | TauCeti.Isogeny.fieldPullback_algebraMap (10/0), TauCeti.CoordinatePullback.xCoord_tautologicalPoint (7/0), WeierstrassCurve.Affine.CoordinateRing.mk_C_eq_algebraMap (6/0), TauCeti.CoordinatePullback.tautologicalPoint_ne_zero (5/0) |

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
| AlgebraicGeometry.Scheme.ConstructibleStratification | AlgebraicGeometry.Scheme.ConstructibleStratification.restrict |  |  |
| Bundle.ContMDiffRiemannianMetric | Bundle.ContMDiffRiemannianMetric.ofLE |  |  |
| CategoryTheory.SpectralSequence.Convergence | CategoryTheory.SpectralSequence.Convergence.restrict |  |  |
| CategoryTheory.SpectralSequence.StrongConvergence | CategoryTheory.SpectralSequence.StrongConvergence.restrict |  |  |
| CategoryTheory.SpectralSequence.WeakConvergence | CategoryTheory.SpectralSequence.WeakConvergence.restrict |  |  |
| ContinuousMap.HomotopyRel | ContinuousMap.HomotopyRel.mono |  |  |
| PartialDiffeomorph | PartialDiffeomorph.ofLE |  |  |
| TauCeti.AppellHumbertData | TauCeti.AppellHumbertData.restrict |  |  |
| TauCeti.ContMDiffAlmostComplexStructure | TauCeti.ContMDiffAlmostComplexStructure.ofLE |  |  |
| TauCeti.ContMDiffAlmostComplexStructureFamily | TauCeti.ContMDiffAlmostComplexStructureFamily.ofLE |  |  |
| TauCeti.ConvexTable | TauCeti.ConvexTable.ofLE |  |  |
| TauCeti.DomainDependentHomSection | TauCeti.DomainDependentHomSection.ofLE |  |  |
| TauCeti.FlowHyperbolicSplitting | TauCeti.FlowHyperbolicSplitting.restrict |  |  |
| TauCeti.GTree.QH | TauCeti.GTree.QH.ofSubset |  |  |
| TauCeti.GaloisRep.TaylorWilesDatum | TauCeti.GaloisRep.TaylorWilesDatum.ofLE |  |  |
| TauCeti.HasseSchmidtDerivation | TauCeti.HasseSchmidtDerivation.restrict |  |  |
| TauCeti.HyperbolicSplitting | TauCeti.HyperbolicSplitting.mono |  |  |
| TauCeti.KSComplex | TauCeti.KSComplex.truncate |  |  |
| TauCeti.LSCategoricalCover | TauCeti.LSCategoricalCover.mono |  |  |
| TauCeti.LazardDelineation | TauCeti.LazardDelineation.restrict |  |  |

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
