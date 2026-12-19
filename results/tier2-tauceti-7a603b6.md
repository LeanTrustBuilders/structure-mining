# Tier 2 on the top families

40 families, 197 laws (the axioms of the API templates).

| Outcome | Laws | Meaning |
| --- | --- | --- |
| derived | 60 | no lemma states it; `exact?` proves it from an extensionality lemma or by unfolding |
| open | 58 | none of the tactics proves it: harder, or false (laws up to isomorphism) |
| present | 34 | a lemma states it (`exact?` finds it) |
| elab_error | 18 | the statement does not elaborate: the law does not apply (no order, wrong binder) |
| ext_simp | 14 | no lemma states it; `ext <;> simp` proves it |
| rfl | 8 | no lemma states it; `rfl` proves it |
| unfold_simp | 4 | no lemma states it; `simp` proves it once the family's operations are unfolded |
| simp_abel | 1 | no lemma states it; `simp` then `abel` proves it (after `ext` if it applies) |

Tier 0 gaps: 86 confirmed, 1 refuted, 24 not tested (no law of the templates uses both operations); precision 99%.

| Family | Gap | Verdict | Outcomes of its laws |
| --- | --- | --- | --- |
| TauCeti.AInfinityAlgebra | map–act.comp | confirmed | ext_simp |
| TauCeti.AInfinityAlgebra | map–act.id | confirmed | ext_simp |
| TauCeti.AInfinityAlgebra | comap–act.comp | untested |  |
| TauCeti.AInfinityAlgebra | comap–act.id | untested |  |
| TauCeti.AInfinityAlgebra | map–comap | untested |  |
| TauCeti.AInfinityCategory | comap–act.comp | confirmed | open |
| TauCeti.AInfinityCategory | comap–act.id | confirmed | open |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp–id | confirmed | derived, derived, ext_simp, ext_simp |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inverse–comp | confirmed | ext_simp, ext_simp, derived |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inverse–id | confirmed | ext_simp, ext_simp |
| TauCeti.CStarAction | map–act.comp | untested |  |
| TauCeti.CStarAction | map–act.id | untested |  |
| TauCeti.Comodule.Hom | projection–pairing | confirmed | derived, derived |
| TauCeti.Comodule.Hom | pairing–comp | confirmed | derived, derived |
| TauCeti.ContinuationSystem | comap–act.comp | confirmed | derived |
| TauCeti.ContinuationSystem | comap–act.id | confirmed | derived |
| TauCeti.ContinuousRep | map–act.comp | confirmed | open |
| TauCeti.ContinuousRep | map–act.id | refuted | present |
| TauCeti.CospanDbl.Cospan | comp–id | confirmed | open, open |
| TauCeti.CrossedSystem | comap–act.comp | confirmed | derived |
| TauCeti.CrossedSystem | comap–act.id | confirmed | derived |
| TauCeti.CrossedSystem | map–comap | untested |  |
| TauCeti.DGHom | comp–id | confirmed | unfold_simp, unfold_simp |
| TauCeti.DGRightModuleCat | comap–act.comp | untested |  |
| TauCeti.DGTwistedObject | map–act.comp | confirmed | derived |
| TauCeti.DGTwistedObject | map–act.id | confirmed | derived |
| TauCeti.Deformation.FramedLift | map–act.comp | untested |  |
| TauCeti.Deformation.FramedLift | map–act.id | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | tensor×–comp | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | tensor×–id | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | swap×–tensor× | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | associator×–tensor× | untested |  |
| TauCeti.ExactEquiv | comp–id | confirmed | open, open, open, open |
| TauCeti.ExactEquiv | inverse–comp | confirmed | open, open, open |
| TauCeti.ExactEquiv | inverse–id | confirmed | open, open |
| TauCeti.FactorSet | comap–act.id | confirmed | rfl |
| TauCeti.FactorSet | map–comap | untested |  |
| TauCeti.FiberHomotopyEquiv | comp–id | confirmed | derived, derived, open, open |
| TauCeti.FiberHomotopyEquiv | inverse–comp | confirmed | open, open, derived |
| TauCeti.FiberHomotopyEquiv | inverse–id | confirmed | open, open |
| TauCeti.Forcing.CompletionMap | map–act.comp | confirmed | derived |
| TauCeti.Forcing.CompletionMap | map–act.id | confirmed | derived |
| TauCeti.Forcing.CompletionMap | comap–act.comp | confirmed | derived |
| TauCeti.Forcing.CompletionMap | comap–act.id | confirmed | derived |
| TauCeti.Forcing.CompletionMap | map–comap | untested |  |
| TauCeti.GTree | comap–act.comp | confirmed | derived |
| TauCeti.GTree | comap–act.id | confirmed | derived |
| TauCeti.GradedExactEquiv | comp–id | confirmed | open, open, open, open |
| TauCeti.GradedExactEquiv | inverse–comp | confirmed | open, open, open |
| TauCeti.GradedExactEquiv | inverse–id | confirmed | open, open |
| TauCeti.GradedObject.TwistingCocycle | comap–act.comp | confirmed | derived |
| TauCeti.GradedObject.TwistingCocycle | comap–act.id | confirmed | derived |
| TauCeti.GradedPairEquiv | comp–id | confirmed | derived, derived, ext_simp, ext_simp |
| TauCeti.GradedPairEquiv | inverse–comp | confirmed | ext_simp, ext_simp, derived |
| TauCeti.GradedPairEquiv | inverse–id | confirmed | ext_simp, ext_simp |
| TauCeti.HasseSchmidtDerivation | map–act.id | confirmed | derived |
| TauCeti.HasseSchmidtDerivation | comap–act.id | confirmed | derived |
| TauCeti.HasseSchmidtDerivation | map–comap | untested |  |
| TauCeti.Huber.PairOfDefinition | map–act.id | confirmed | open |
| TauCeti.Huber.PairOfDefinition | comap–act.comp | confirmed | rfl |
| TauCeti.Huber.PairOfDefinition | comap–act.id | confirmed | rfl |
| TauCeti.Huber.PairOfDefinition | map–comap | confirmed | open |
| TauCeti.Isogeny | inverse–id | confirmed | open, open |
| TauCeti.KnotCobordism | inverse–comp | confirmed | open |
| TauCeti.KnotCobordism | map–act.comp | confirmed | open |
| TauCeti.KnotCobordism | map–act.id | confirmed | open |
| TauCeti.KnotCobordism | comap–act.comp | confirmed | open |
| TauCeti.KnotCobordism | comap–act.id | confirmed | open |
| TauCeti.LinearHomotopyEquiv | comp–id | confirmed | ext_simp, ext_simp, open, open |
| TauCeti.LinearHomotopyEquiv | inverse–comp | confirmed | open, open, derived |
| TauCeti.LinearHomotopyEquiv | inverse–id | confirmed | open, open |
| TauCeti.LyndonLength | map–act.comp | untested |  |
| TauCeti.LyndonLength | map–act.id | untested |  |
| TauCeti.NormalCrystal | map–act.comp | confirmed | ext_simp |
| TauCeti.NormalCrystal | map–act.id | confirmed | ext_simp |
| TauCeti.PairColorSystem | map–act.comp | confirmed | derived |
| TauCeti.PairColorSystem | map–act.id | confirmed | derived |
| TauCeti.PairColorSystem | map–comap | untested |  |
| TauCeti.ProfiniteGroupExtension | map–act.comp | confirmed | open |
| TauCeti.ProfiniteGroupExtension | map–act.id | confirmed | open |
| TauCeti.RelationalConfiguration | map–act.comp | confirmed | open |
| TauCeti.RelationalConfiguration | map–act.id | confirmed | open |
| TauCeti.SkewAdjointCliffordSystem | map–act.comp | confirmed | derived |
| TauCeti.SkewAdjointCliffordSystem | map–act.id | confirmed | derived |
| TauCeti.SkewAdjointCliffordSystem | comap–act.comp | confirmed | derived |
| TauCeti.SkewAdjointCliffordSystem | comap–act.id | confirmed | derived |
| TauCeti.SkewAdjointCliffordSystem | map–comap | untested |  |
| TauCeti.SmoothEmbedding | copy–tensor× | untested |  |
| TauCeti.SmoothEmbedding | tensor×–id | untested |  |
| TauCeti.SmoothEmbedding | map–act.id | confirmed | derived |
| TauCeti.SmoothEmbedding | comap–act.id | confirmed | derived |
| TauCeti.SmoothEmbedding | map–comap | confirmed | open |
| TauCeti.SplitTitsSystem | comap–act.comp | confirmed | open |
| TauCeti.SplitTitsSystem | comap–act.id | confirmed | open |
| TauCeti.SquareZeroExtension | map–act.comp | confirmed | open |
| TauCeti.SquareZeroExtension | map–act.id | confirmed | open |
| TauCeti.StagedPartial | map–act.comp | confirmed | ext_simp |
| TauCeti.StagedPartial | map–act.id | confirmed | ext_simp |
| TauCeti.StagedPartial | comap–act.comp | confirmed | derived |
| TauCeti.StagedPartial | comap–act.id | confirmed | derived |
| TauCeti.StagedPartial | map–comap | untested |  |
| TauCeti.StarHomotopyEquiv | comp–id | confirmed | derived, derived, open, open |
| TauCeti.StarHomotopyEquiv | inverse–comp | confirmed | open, open, derived |
| TauCeti.StarHomotopyEquiv | inverse–id | confirmed | open, open |
| TauCeti.TopologicalGroupExtension | map–act.comp | confirmed | open |
| TauCeti.TopologicalGroupExtension | map–act.id | confirmed | open |
| TauCeti.TopologicalGroupExtension | comap–act.comp | confirmed | open |
| TauCeti.TopologicalGroupExtension | comap–act.id | confirmed | open |
| TauCeti.TopologicalGroupExtension | map–comap | untested |  |
| TauCeti.TypeDStructure | map–act.comp | confirmed | derived |
| TauCeti.TypeDStructure | map–act.id | confirmed | derived |

## What the families may already have

Families named inside or around each family (with their roles), and theorems stating its
composition or identity together with the morphisms of a Mathlib category: the family may
already sit in one, whose API then applies.

| Family | Related families | Theorems into a category |
| --- | --- | --- |
| TauCeti.AlgebraicGeometry.RigidifiedIso |  | `TauCeti.AlgebraicGeometry.RigidifiedIso.refl_iso`, `TauCeti.AlgebraicGeometry.RigidifiedIso.trans_iso` |
| TauCeti.Comodule.Hom |  | `TauCeti.Comodule.Cohomology.cochainComplexMap_comp`, `TauCeti.Comodule.Cohomology.cochainComplexMap_id`, `TauCeti.ComoduleCat.ofHom_comp` and 11 more |
| TauCeti.CospanDbl.Cospan |  | `TauCeti.CospanDbl.Cospan.comp_apex`, `TauCeti.CospanDbl.Cospan.comp_left`, `TauCeti.CospanDbl.Cospan.comp_right` and 27 more |
| TauCeti.DGHom |  | `TauCeti.AInfinityRightModuleCat.homEquivDGCycles_id`, `TauCeti.DGBimoduleCat.homLinearEquivDGCycles_id`, `TauCeti.DGFunctor.homEquivDGCycles_comp` and 35 more |
| TauCeti.GradedExactEquiv |  | `TauCeti.GradedExactEquiv.refl_commShift_hom_app`, `TauCeti.GradedExactEquiv.trans_commShift_hom_app` |
| TauCeti.Isogeny | `TauCeti.Isogeny.Hom` (comp, id, inverse) | `TauCeti.Isogeny.toProjModelHom_comp`, `TauCeti.Isogeny.toProjModelHom_id` |
| TauCeti.NormalCrystal | `TauCeti.NormalCrystal.SimilarityHom` (comp, id) |  |
| TauCeti.RelationalConfiguration | `TauCeti.RelationalConfiguration.Atom` (map) |  |

| Family | Law | Outcome | Existing lemma |
| --- | --- | --- | --- |
| TauCeti.AInfinityAlgebra | map_id | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_comp | ext_simp |  |
| TauCeti.AInfinityCategory | comap_id | open |  |
| TauCeti.AInfinityCategory | comap_comp | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_assoc | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | id_comp | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_id | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp_self | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_inv_self | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_dual | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_comp | derived |  |
| TauCeti.CStarAction | comap_id | present | TauCeti.CStarAction.comp_id |
| TauCeti.CStarAction | comap_comp | derived | TauCeti.CStarAction.ext |
| TauCeti.Comodule.Hom | comp_assoc | present | TauCeti.Comodule.Hom.comp_assoc |
| TauCeti.Comodule.Hom | id_comp | present | TauCeti.Comodule.Hom.id_comp |
| TauCeti.Comodule.Hom | comp_id | present | TauCeti.Comodule.Hom.comp_id |
| TauCeti.Comodule.Hom | add_comp | present | TauCeti.Comodule.Hom.add_comp |
| TauCeti.Comodule.Hom | comp_add | present | TauCeti.Comodule.Hom.comp_add |
| TauCeti.Comodule.Hom | fst_comp_lift | derived |  |
| TauCeti.Comodule.Hom | snd_comp_lift | derived |  |
| TauCeti.Comodule.Hom | hom_ext | open |  |
| TauCeti.Comodule.Hom | desc_comp_inl | ext_simp |  |
| TauCeti.Comodule.Hom | desc_comp_inr | ext_simp |  |
| TauCeti.Comodule.Hom | hom_ext' | open |  |
| TauCeti.Comodule.Hom | zero_comp | present | TauCeti.Comodule.Hom.zero_comp |
| TauCeti.Comodule.Hom | comp_zero | present | TauCeti.Comodule.Hom.comp_zero |
| TauCeti.Comodule.Hom | fst_comp_inl | derived |  |
| TauCeti.Comodule.Hom | snd_comp_inl | rfl |  |
| TauCeti.Comodule.Hom | fst_comp_inr | rfl |  |
| TauCeti.Comodule.Hom | snd_comp_inr | derived |  |
| TauCeti.Comodule.Hom | inl_comp_fst_add_inr_comp_snd | open |  |
| TauCeti.ContinuationSystem | comap_id | derived | Function.comp |
| TauCeti.ContinuationSystem | comap_comp | derived | Function.comp |
| TauCeti.ContinuousRep | map_id | present | TauCeti.ContinuousRep.eq_descend_of_res_eq |
| TauCeti.ContinuousRep | map_comp | open |  |
| TauCeti.ContinuousRep | comap_id | present | TauCeti.ContinuousRep.res_id |
| TauCeti.ContinuousRep | comap_comp | derived | TauCeti.ContinuousRep.ext |
| TauCeti.ContinuousRep | gc_map_comap | elab_error |  |
| TauCeti.ContinuousRep | map_inf_comap | elab_error |  |
| TauCeti.CospanDbl.Cospan | comp_assoc | open |  |
| TauCeti.CospanDbl.Cospan | id_comp | open |  |
| TauCeti.CospanDbl.Cospan | comp_id | open |  |
| TauCeti.CrossedSystem | map_id | present | TauCeti.CrossedSystem.map_refl |
| TauCeti.CrossedSystem | map_comp | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_id | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_comp | derived | TauCeti.CrossedSystem.ext |
| TauCeti.DGHom | comp_assoc | open |  |
| TauCeti.DGHom | id_comp | unfold_simp |  |
| TauCeti.DGHom | comp_id | unfold_simp |  |
| TauCeti.DGHom | add_comp | present | TauCeti.dgCompZero_add |
| TauCeti.DGHom | comp_add | present | TauCeti.add_dgCompZero |
| TauCeti.DGHom | zero_comp | unfold_simp |  |
| TauCeti.DGHom | comp_zero | unfold_simp |  |
| TauCeti.DGRightModuleCat | gc_map_comap | elab_error |  |
| TauCeti.DGRightModuleCat | map_inf_comap | elab_error |  |
| TauCeti.DGTwistedObject | map_id | derived | Function.comp |
| TauCeti.DGTwistedObject | map_comp | derived | Function.comp |
| TauCeti.Deformation.FramedLift | comap_id | present | TauCeti.Deformation.FramedLift.comapFrame_id |
| TauCeti.Deformation.FramedLift | comap_comp | present | TauCeti.Deformation.FramedLift.comapFrame_comp |
| TauCeti.Diffeology.DSmoothEquiv | comp_assoc | derived | TauCeti.Diffeology.DSmoothEquiv.ext |
| TauCeti.Diffeology.DSmoothEquiv | id_comp | present | TauCeti.Diffeology.DSmoothEquiv.trans_refl |
| TauCeti.Diffeology.DSmoothEquiv | comp_id | present | TauCeti.Diffeology.DSmoothEquiv.refl_trans |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp_self | present | TauCeti.Diffeology.DSmoothEquiv.self_trans_symm |
| TauCeti.Diffeology.DSmoothEquiv | comp_inv_self | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans_self |
| TauCeti.Diffeology.DSmoothEquiv | dual_dual | present | TauCeti.Diffeology.DSmoothEquiv.symm_symm |
| TauCeti.Diffeology.DSmoothEquiv | dual_comp | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans |
| TauCeti.Diffeology.DSmoothEquiv | hom_ext | open |  |
| TauCeti.ExactEquiv | comp_assoc | open |  |
| TauCeti.ExactEquiv | id_comp | open |  |
| TauCeti.ExactEquiv | comp_id | open |  |
| TauCeti.ExactEquiv | inv_comp_self | open |  |
| TauCeti.ExactEquiv | comp_inv_self | open |  |
| TauCeti.ExactEquiv | dual_dual | present | TauCeti.ExactEquiv.symm_symm |
| TauCeti.ExactEquiv | dual_comp | open |  |
| TauCeti.FactorSet | map_id | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | map_comp | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | comap_id | rfl |  |
| TauCeti.FactorSet | comap_comp | rfl |  |
| TauCeti.FiberHomotopyEquiv | comp_assoc | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | id_comp | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | comp_id | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | inv_comp_self | open |  |
| TauCeti.FiberHomotopyEquiv | comp_inv_self | open |  |
| TauCeti.FiberHomotopyEquiv | dual_dual | present | TauCeti.FiberHomotopyEquiv.symm_symm |
| TauCeti.FiberHomotopyEquiv | dual_comp | derived | Function.comp |
| TauCeti.Forcing.CompletionMap | map_id | derived |  |
| TauCeti.Forcing.CompletionMap | map_comp | derived |  |
| TauCeti.Forcing.CompletionMap | comap_id | derived |  |
| TauCeti.Forcing.CompletionMap | comap_comp | derived |  |
| TauCeti.GTree | comap_id | derived | Function.comp |
| TauCeti.GTree | comap_comp | derived | Function.comp |
| TauCeti.GradedExactEquiv | comp_assoc | open |  |
| TauCeti.GradedExactEquiv | id_comp | open |  |
| TauCeti.GradedExactEquiv | comp_id | open |  |
| TauCeti.GradedExactEquiv | inv_comp_self | open |  |
| TauCeti.GradedExactEquiv | comp_inv_self | open |  |
| TauCeti.GradedExactEquiv | dual_dual | open |  |
| TauCeti.GradedExactEquiv | dual_comp | open |  |
| TauCeti.GradedObject.TwistingCocycle | comap_id | derived |  |
| TauCeti.GradedObject.TwistingCocycle | comap_comp | derived |  |
| TauCeti.GradedPairEquiv | comp_assoc | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | id_comp | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | comp_id | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_comp_self | ext_simp |  |
| TauCeti.GradedPairEquiv | comp_inv_self | ext_simp |  |
| TauCeti.GradedPairEquiv | dual_dual | present | TauCeti.GradedPairEquiv.symm_symm |
| TauCeti.GradedPairEquiv | dual_comp | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.HasseSchmidtDerivation | map_id | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | map_comp | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_id | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_comp | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | gc_map_comap | elab_error |  |
| TauCeti.HasseSchmidtDerivation | map_inf_comap | elab_error |  |
| TauCeti.Huber.PairOfDefinition | map_id | open |  |
| TauCeti.Huber.PairOfDefinition | map_comp | open |  |
| TauCeti.Huber.PairOfDefinition | comap_id | rfl |  |
| TauCeti.Huber.PairOfDefinition | comap_comp | rfl |  |
| TauCeti.Huber.PairOfDefinition | gc_map_comap | open |  |
| TauCeti.Huber.PairOfDefinition | map_inf_comap | elab_error |  |
| TauCeti.Isogeny | comp_assoc | present | TauCeti.Isogeny.comp_assoc |
| TauCeti.Isogeny | id_comp | present | TauCeti.Isogeny.id_comp |
| TauCeti.Isogeny | comp_id | present | TauCeti.Isogeny.comp_id |
| TauCeti.Isogeny | inv_comp_self | open |  |
| TauCeti.Isogeny | comp_inv_self | open |  |
| TauCeti.Isogeny | dual_dual | present | TauCeti.Isogeny.dual_dual |
| TauCeti.Isogeny | dual_comp | present | TauCeti.Isogeny.dual_comp_dual |
| TauCeti.Isogeny | add_comp | open |  |
| TauCeti.Isogeny | comp_add | open |  |
| TauCeti.Isogeny | zero_comp | elab_error |  |
| TauCeti.Isogeny | comp_zero | elab_error |  |
| TauCeti.KnotCobordism | comp_assoc | open |  |
| TauCeti.KnotCobordism | dual_dual | present | TauCeti.KnotCobordism.symm_symm |
| TauCeti.KnotCobordism | dual_comp | open |  |
| TauCeti.KnotCobordism | add_comp | open |  |
| TauCeti.KnotCobordism | comp_add | open |  |
| TauCeti.KnotCobordism | zero_comp | elab_error |  |
| TauCeti.KnotCobordism | comp_zero | elab_error |  |
| TauCeti.KnotCobordism | map_id | open |  |
| TauCeti.KnotCobordism | map_comp | open |  |
| TauCeti.KnotCobordism | comap_id | open |  |
| TauCeti.KnotCobordism | comap_comp | open |  |
| TauCeti.KnotCobordism | gc_map_comap | elab_error |  |
| TauCeti.KnotCobordism | map_inf_comap | elab_error |  |
| TauCeti.LinearHomotopyEquiv | comp_assoc | simp_abel |  |
| TauCeti.LinearHomotopyEquiv | id_comp | ext_simp |  |
| TauCeti.LinearHomotopyEquiv | comp_id | ext_simp |  |
| TauCeti.LinearHomotopyEquiv | inv_comp_self | open |  |
| TauCeti.LinearHomotopyEquiv | comp_inv_self | open |  |
| TauCeti.LinearHomotopyEquiv | dual_dual | present | TauCeti.LinearHomotopyEquiv.symm_symm |
| TauCeti.LinearHomotopyEquiv | dual_comp | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LyndonLength | comap_id | rfl |  |
| TauCeti.LyndonLength | comap_comp | rfl |  |
| TauCeti.NormalCrystal | map_id | ext_simp |  |
| TauCeti.NormalCrystal | map_comp | ext_simp |  |
| TauCeti.PairColorSystem | map_id | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | map_comp | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | comap_id | present | TauCeti.PairColorSystem.comap_refl |
| TauCeti.PairColorSystem | comap_comp | present | TauCeti.PairColorSystem.comap_comap |
| TauCeti.ProfiniteGroupExtension | map_id | open |  |
| TauCeti.ProfiniteGroupExtension | map_comp | open |  |
| TauCeti.RelationalConfiguration | map_id | open |  |
| TauCeti.RelationalConfiguration | map_comp | open |  |
| TauCeti.RelationalConfiguration | comap_id | elab_error |  |
| TauCeti.RelationalConfiguration | comap_comp | elab_error |  |
| TauCeti.SkewAdjointCliffordSystem | map_id | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | map_comp | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_id | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_comp | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SmoothEmbedding | map_id | derived |  |
| TauCeti.SmoothEmbedding | map_comp | derived |  |
| TauCeti.SmoothEmbedding | comap_id | derived |  |
| TauCeti.SmoothEmbedding | comap_comp | derived |  |
| TauCeti.SmoothEmbedding | gc_map_comap | open |  |
| TauCeti.SmoothEmbedding | map_inf_comap | elab_error |  |
| TauCeti.SplitTitsSystem | comap_id | open |  |
| TauCeti.SplitTitsSystem | comap_comp | open |  |
| TauCeti.SquareZeroExtension | map_id | open |  |
| TauCeti.SquareZeroExtension | map_comp | open |  |
| TauCeti.StagedPartial | map_id | ext_simp |  |
| TauCeti.StagedPartial | map_comp | ext_simp |  |
| TauCeti.StagedPartial | comap_id | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | comap_comp | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | gc_map_comap | elab_error |  |
| TauCeti.StagedPartial | map_inf_comap | elab_error |  |
| TauCeti.StarHomotopyEquiv | comp_assoc | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | id_comp | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | comp_id | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | inv_comp_self | open |  |
| TauCeti.StarHomotopyEquiv | comp_inv_self | open |  |
| TauCeti.StarHomotopyEquiv | dual_dual | present | TauCeti.StarHomotopyEquiv.symm_symm |
| TauCeti.StarHomotopyEquiv | dual_comp | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.TopologicalGroupExtension | map_id | open |  |
| TauCeti.TopologicalGroupExtension | map_comp | open |  |
| TauCeti.TopologicalGroupExtension | comap_id | open |  |
| TauCeti.TopologicalGroupExtension | comap_comp | open |  |
| TauCeti.TypeDStructure | map_id | derived | TauCeti.TypeDStructure.ext |
| TauCeti.TypeDStructure | map_comp | derived | TauCeti.TypeDStructure.ext |
