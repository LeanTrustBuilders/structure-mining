# Tier 2 on the top families

40 families, 220 laws.

| Outcome | Laws | Meaning |
| --- | --- | --- |
| derived | 70 | no lemma states it; `exact?` proves it from an extensionality lemma or by unfolding |
| elab_error | 56 | the statement does not elaborate: the law does not apply (no order, wrong binder) |
| open | 46 | none of the tactics proves it: harder, or false (laws up to isomorphism) |
| present | 31 | a lemma states it (`exact?` finds it) |
| ext_simp | 14 | no lemma states it; `ext <;> simp` proves it |
| unfold_simp | 3 | no lemma states it; `simp` proves it once the family's operations are unfolded |

Tier 0 gaps: 80 confirmed, 1 refuted, 30 not tested (no law of these templates applies); precision 99%.

| Family | Gap | Verdict | Outcomes of its laws |
| --- | --- | --- | --- |
| TauCeti.AInfinityAlgebra | map–act.comp | confirmed | ext_simp |
| TauCeti.AInfinityAlgebra | map–act.id | confirmed | ext_simp |
| TauCeti.AInfinityAlgebra | comap–act.comp | untested |  |
| TauCeti.AInfinityAlgebra | comap–act.id | untested |  |
| TauCeti.AInfinityAlgebra | map–comap | untested |  |
| TauCeti.AInfinityCategory | comap–act.comp | confirmed | open |
| TauCeti.AInfinityCategory | comap–act.id | confirmed | open |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp–id | confirmed | derived, derived |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inverse–comp | confirmed | derived, ext_simp, ext_simp |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inverse–id | confirmed | derived |
| TauCeti.CStarAction | map–act.comp | untested |  |
| TauCeti.CStarAction | map–act.id | untested |  |
| TauCeti.Comodule.Hom | projection–pairing | confirmed | derived, derived, derived |
| TauCeti.Comodule.Hom | pairing–comp | confirmed | derived |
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
| TauCeti.ExactEquiv | comp–id | confirmed | open, open |
| TauCeti.ExactEquiv | inverse–comp | confirmed | open, open, open |
| TauCeti.ExactEquiv | inverse–id | confirmed | derived |
| TauCeti.FactorSet | comap–act.id | confirmed | derived |
| TauCeti.FactorSet | map–comap | untested |  |
| TauCeti.FiberHomotopyEquiv | comp–id | confirmed | derived, derived |
| TauCeti.FiberHomotopyEquiv | inverse–comp | confirmed | derived, open, open |
| TauCeti.FiberHomotopyEquiv | inverse–id | confirmed | derived |
| TauCeti.Forcing.CompletionMap | map–act.comp | confirmed | derived |
| TauCeti.Forcing.CompletionMap | map–act.id | confirmed | derived |
| TauCeti.Forcing.CompletionMap | comap–act.comp | confirmed | derived |
| TauCeti.Forcing.CompletionMap | comap–act.id | confirmed | derived |
| TauCeti.Forcing.CompletionMap | map–comap | untested |  |
| TauCeti.GTree | comap–act.comp | confirmed | derived |
| TauCeti.GTree | comap–act.id | confirmed | derived |
| TauCeti.GradedExactEquiv | comp–id | confirmed | open, open |
| TauCeti.GradedExactEquiv | inverse–comp | confirmed | open, open, open |
| TauCeti.GradedExactEquiv | inverse–id | confirmed | open |
| TauCeti.GradedObject.TwistingCocycle | comap–act.comp | confirmed | derived |
| TauCeti.GradedObject.TwistingCocycle | comap–act.id | confirmed | derived |
| TauCeti.GradedPairEquiv | comp–id | confirmed | derived, derived |
| TauCeti.GradedPairEquiv | inverse–comp | confirmed | derived, ext_simp, ext_simp |
| TauCeti.GradedPairEquiv | inverse–id | confirmed | derived |
| TauCeti.HasseSchmidtDerivation | map–act.id | confirmed | derived |
| TauCeti.HasseSchmidtDerivation | comap–act.id | confirmed | derived |
| TauCeti.HasseSchmidtDerivation | map–comap | untested |  |
| TauCeti.Huber.PairOfDefinition | map–act.id | confirmed | open |
| TauCeti.Huber.PairOfDefinition | comap–act.comp | confirmed | derived |
| TauCeti.Huber.PairOfDefinition | comap–act.id | confirmed | derived |
| TauCeti.Huber.PairOfDefinition | map–comap | untested |  |
| TauCeti.Isogeny | inverse–id | confirmed | unfold_simp |
| TauCeti.KnotCobordism | inverse–comp | confirmed | open |
| TauCeti.KnotCobordism | map–act.comp | untested |  |
| TauCeti.KnotCobordism | map–act.id | confirmed | open |
| TauCeti.KnotCobordism | comap–act.comp | untested |  |
| TauCeti.KnotCobordism | comap–act.id | confirmed | open |
| TauCeti.LinearHomotopyEquiv | comp–id | confirmed | ext_simp, ext_simp |
| TauCeti.LinearHomotopyEquiv | inverse–comp | confirmed | derived, open, open |
| TauCeti.LinearHomotopyEquiv | inverse–id | confirmed | derived |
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
| TauCeti.SmoothEmbedding | map–comap | untested |  |
| TauCeti.SplitTitsSystem | comap–act.comp | confirmed | open |
| TauCeti.SplitTitsSystem | comap–act.id | confirmed | open |
| TauCeti.SquareZeroExtension | map–act.comp | confirmed | open |
| TauCeti.SquareZeroExtension | map–act.id | confirmed | open |
| TauCeti.StagedPartial | map–act.comp | confirmed | ext_simp |
| TauCeti.StagedPartial | map–act.id | confirmed | ext_simp |
| TauCeti.StagedPartial | comap–act.comp | confirmed | derived |
| TauCeti.StagedPartial | comap–act.id | confirmed | derived |
| TauCeti.StagedPartial | map–comap | untested |  |
| TauCeti.StarHomotopyEquiv | comp–id | confirmed | derived, derived |
| TauCeti.StarHomotopyEquiv | inverse–comp | confirmed | derived, open, open |
| TauCeti.StarHomotopyEquiv | inverse–id | confirmed | derived |
| TauCeti.TopologicalGroupExtension | map–act.comp | untested |  |
| TauCeti.TopologicalGroupExtension | map–act.id | untested |  |
| TauCeti.TopologicalGroupExtension | comap–act.comp | confirmed | open |
| TauCeti.TopologicalGroupExtension | comap–act.id | confirmed | open |
| TauCeti.TopologicalGroupExtension | map–comap | untested |  |
| TauCeti.TypeDStructure | map–act.comp | confirmed | derived |
| TauCeti.TypeDStructure | map–act.id | confirmed | derived |

| Family | Law | Outcome | Existing lemma |
| --- | --- | --- | --- |
| TauCeti.AInfinityAlgebra | map_id | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_comp | ext_simp |  |
| TauCeti.AInfinityAlgebra | gc | elab_error |  |
| TauCeti.AInfinityAlgebra | map_comap_le | elab_error |  |
| TauCeti.AInfinityAlgebra | le_comap_map | elab_error |  |
| TauCeti.AInfinityCategory | comap_id | open |  |
| TauCeti.AInfinityCategory | comap_comp | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_assoc | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | id_comp | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_id | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_inv | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_id | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp_self | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_inv_self | ext_simp |  |
| TauCeti.CStarAction | comap_id | present | TauCeti.CStarAction.comp_id |
| TauCeti.CStarAction | comap_comp | derived | TauCeti.CStarAction.ext |
| TauCeti.CStarAction | gc | elab_error |  |
| TauCeti.CStarAction | map_comap_le | elab_error |  |
| TauCeti.CStarAction | le_comap_map | elab_error |  |
| TauCeti.Comodule.Hom | comp_assoc | present | TauCeti.Comodule.Hom.comp_assoc |
| TauCeti.Comodule.Hom | id_comp | present | TauCeti.Comodule.Hom.id_comp |
| TauCeti.Comodule.Hom | comp_id | present | TauCeti.Comodule.Hom.comp_id |
| TauCeti.Comodule.Hom | fst_comp_lift | derived |  |
| TauCeti.Comodule.Hom | snd_comp_lift | derived |  |
| TauCeti.Comodule.Hom | lift_fst_snd | derived |  |
| TauCeti.Comodule.Hom | lift_comp | derived |  |
| TauCeti.Comodule.Hom | desc_comp_inl | ext_simp |  |
| TauCeti.Comodule.Hom | desc_comp_inr | ext_simp |  |
| TauCeti.Comodule.Hom | fst_comp_inl | derived |  |
| TauCeti.Comodule.Hom | snd_comp_inr | derived |  |
| TauCeti.ContinuationSystem | comap_id | derived | Function.comp |
| TauCeti.ContinuationSystem | comap_comp | derived | Function.comp |
| TauCeti.ContinuousRep | map_id | present | TauCeti.ContinuousRep.eq_descend_of_res_eq |
| TauCeti.ContinuousRep | map_comp | open |  |
| TauCeti.ContinuousRep | comap_id | present | TauCeti.ContinuousRep.res_id |
| TauCeti.ContinuousRep | comap_comp | derived | TauCeti.ContinuousRep.ext |
| TauCeti.ContinuousRep | gc | elab_error |  |
| TauCeti.ContinuousRep | map_comap_le | elab_error |  |
| TauCeti.ContinuousRep | le_comap_map | elab_error |  |
| TauCeti.CospanDbl.Cospan | comp_assoc | open |  |
| TauCeti.CospanDbl.Cospan | id_comp | open |  |
| TauCeti.CospanDbl.Cospan | comp_id | open |  |
| TauCeti.CrossedSystem | map_id | present | TauCeti.CrossedSystem.map_refl |
| TauCeti.CrossedSystem | map_comp | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_id | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_comp | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | gc | elab_error |  |
| TauCeti.CrossedSystem | map_comap_le | elab_error |  |
| TauCeti.CrossedSystem | le_comap_map | elab_error |  |
| TauCeti.DGHom | comp_assoc | open |  |
| TauCeti.DGHom | id_comp | unfold_simp |  |
| TauCeti.DGHom | comp_id | unfold_simp |  |
| TauCeti.DGRightModuleCat | gc | elab_error |  |
| TauCeti.DGRightModuleCat | map_comap_le | elab_error |  |
| TauCeti.DGRightModuleCat | le_comap_map | elab_error |  |
| TauCeti.DGTwistedObject | map_id | derived | Function.comp |
| TauCeti.DGTwistedObject | map_comp | derived | Function.comp |
| TauCeti.Deformation.FramedLift | comap_id | present | TauCeti.Deformation.FramedLift.comapFrame_id |
| TauCeti.Deformation.FramedLift | comap_comp | present | TauCeti.Deformation.FramedLift.comapFrame_comp |
| TauCeti.Deformation.FramedLift | gc | elab_error |  |
| TauCeti.Deformation.FramedLift | map_comap_le | elab_error |  |
| TauCeti.Deformation.FramedLift | le_comap_map | elab_error |  |
| TauCeti.Diffeology.DSmoothEquiv | comp_assoc | derived | TauCeti.Diffeology.DSmoothEquiv.ext |
| TauCeti.Diffeology.DSmoothEquiv | id_comp | present | TauCeti.Diffeology.DSmoothEquiv.trans_refl |
| TauCeti.Diffeology.DSmoothEquiv | comp_id | present | TauCeti.Diffeology.DSmoothEquiv.refl_trans |
| TauCeti.Diffeology.DSmoothEquiv | inv_inv | present | TauCeti.Diffeology.DSmoothEquiv.symm_symm |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans |
| TauCeti.Diffeology.DSmoothEquiv | inv_id | present | TauCeti.Diffeology.DSmoothEquiv.symm_refl |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp_self | present | TauCeti.Diffeology.DSmoothEquiv.self_trans_symm |
| TauCeti.Diffeology.DSmoothEquiv | comp_inv_self | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans_self |
| TauCeti.ExactEquiv | comp_assoc | open |  |
| TauCeti.ExactEquiv | id_comp | open |  |
| TauCeti.ExactEquiv | comp_id | open |  |
| TauCeti.ExactEquiv | inv_inv | present | TauCeti.ExactEquiv.symm_symm |
| TauCeti.ExactEquiv | inv_comp | open |  |
| TauCeti.ExactEquiv | inv_id | derived | TauCeti.ExactEquiv.ext |
| TauCeti.ExactEquiv | inv_comp_self | open |  |
| TauCeti.ExactEquiv | comp_inv_self | open |  |
| TauCeti.FactorSet | comap_id | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | comap_comp | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | gc | elab_error |  |
| TauCeti.FactorSet | map_comap_le | elab_error |  |
| TauCeti.FactorSet | le_comap_map | elab_error |  |
| TauCeti.FiberHomotopyEquiv | comp_assoc | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | id_comp | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | comp_id | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | inv_inv | present | TauCeti.FiberHomotopyEquiv.symm_symm |
| TauCeti.FiberHomotopyEquiv | inv_comp | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | inv_id | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | inv_comp_self | open |  |
| TauCeti.FiberHomotopyEquiv | comp_inv_self | open |  |
| TauCeti.Forcing.CompletionMap | map_id | derived |  |
| TauCeti.Forcing.CompletionMap | map_comp | derived |  |
| TauCeti.Forcing.CompletionMap | comap_id | derived |  |
| TauCeti.Forcing.CompletionMap | comap_comp | derived |  |
| TauCeti.Forcing.CompletionMap | gc | elab_error |  |
| TauCeti.Forcing.CompletionMap | map_comap_le | elab_error |  |
| TauCeti.Forcing.CompletionMap | le_comap_map | elab_error |  |
| TauCeti.GTree | comap_id | derived | Function.comp |
| TauCeti.GTree | comap_comp | derived | Function.comp |
| TauCeti.GradedExactEquiv | comp_assoc | open |  |
| TauCeti.GradedExactEquiv | id_comp | open |  |
| TauCeti.GradedExactEquiv | comp_id | open |  |
| TauCeti.GradedExactEquiv | inv_inv | open |  |
| TauCeti.GradedExactEquiv | inv_comp | open |  |
| TauCeti.GradedExactEquiv | inv_id | open |  |
| TauCeti.GradedExactEquiv | inv_comp_self | open |  |
| TauCeti.GradedExactEquiv | comp_inv_self | open |  |
| TauCeti.GradedObject.TwistingCocycle | comap_id | derived |  |
| TauCeti.GradedObject.TwistingCocycle | comap_comp | derived |  |
| TauCeti.GradedPairEquiv | comp_assoc | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | id_comp | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | comp_id | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_inv | present | TauCeti.GradedPairEquiv.symm_symm |
| TauCeti.GradedPairEquiv | inv_comp | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_id | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_comp_self | ext_simp |  |
| TauCeti.GradedPairEquiv | comp_inv_self | ext_simp |  |
| TauCeti.HasseSchmidtDerivation | map_id | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | map_comp | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_id | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_comp | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | gc | elab_error |  |
| TauCeti.HasseSchmidtDerivation | map_comap_le | elab_error |  |
| TauCeti.HasseSchmidtDerivation | le_comap_map | elab_error |  |
| TauCeti.Huber.PairOfDefinition | map_id | open |  |
| TauCeti.Huber.PairOfDefinition | map_comp | open |  |
| TauCeti.Huber.PairOfDefinition | comap_id | derived | Function.comp |
| TauCeti.Huber.PairOfDefinition | comap_comp | derived | Function.comp |
| TauCeti.Huber.PairOfDefinition | gc | elab_error |  |
| TauCeti.Huber.PairOfDefinition | map_comap_le | elab_error |  |
| TauCeti.Huber.PairOfDefinition | le_comap_map | elab_error |  |
| TauCeti.Isogeny | comp_assoc | present | TauCeti.Isogeny.comp_assoc |
| TauCeti.Isogeny | id_comp | present | TauCeti.Isogeny.id_comp |
| TauCeti.Isogeny | comp_id | present | TauCeti.Isogeny.comp_id |
| TauCeti.Isogeny | inv_inv | present | TauCeti.Isogeny.dual_dual |
| TauCeti.Isogeny | inv_comp | present | TauCeti.Isogeny.dual_comp_dual |
| TauCeti.Isogeny | inv_id | unfold_simp |  |
| TauCeti.Isogeny | inv_comp_self | open |  |
| TauCeti.Isogeny | comp_inv_self | open |  |
| TauCeti.KnotCobordism | comp_assoc | open |  |
| TauCeti.KnotCobordism | inv_inv | present | TauCeti.KnotCobordism.symm_symm |
| TauCeti.KnotCobordism | inv_comp | open |  |
| TauCeti.KnotCobordism | map_id | open |  |
| TauCeti.KnotCobordism | comap_id | open |  |
| TauCeti.KnotCobordism | gc | elab_error |  |
| TauCeti.KnotCobordism | map_comap_le | elab_error |  |
| TauCeti.KnotCobordism | le_comap_map | elab_error |  |
| TauCeti.LinearHomotopyEquiv | comp_assoc | open |  |
| TauCeti.LinearHomotopyEquiv | id_comp | ext_simp |  |
| TauCeti.LinearHomotopyEquiv | comp_id | ext_simp |  |
| TauCeti.LinearHomotopyEquiv | inv_inv | present | TauCeti.LinearHomotopyEquiv.symm_symm |
| TauCeti.LinearHomotopyEquiv | inv_comp | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LinearHomotopyEquiv | inv_id | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LinearHomotopyEquiv | inv_comp_self | open |  |
| TauCeti.LinearHomotopyEquiv | comp_inv_self | open |  |
| TauCeti.LyndonLength | comap_id | present | TauCeti.LyndonLength.comap_id |
| TauCeti.LyndonLength | comap_comp | present | TauCeti.LyndonLength.comap_comp |
| TauCeti.LyndonLength | gc | elab_error |  |
| TauCeti.LyndonLength | map_comap_le | elab_error |  |
| TauCeti.LyndonLength | le_comap_map | elab_error |  |
| TauCeti.NormalCrystal | map_id | ext_simp |  |
| TauCeti.NormalCrystal | map_comp | ext_simp |  |
| TauCeti.PairColorSystem | map_id | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | map_comp | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | comap_id | present | TauCeti.PairColorSystem.comap_refl |
| TauCeti.PairColorSystem | comap_comp | present | TauCeti.PairColorSystem.comap_comap |
| TauCeti.PairColorSystem | gc | elab_error |  |
| TauCeti.PairColorSystem | map_comap_le | elab_error |  |
| TauCeti.PairColorSystem | le_comap_map | elab_error |  |
| TauCeti.ProfiniteGroupExtension | map_id | open |  |
| TauCeti.ProfiniteGroupExtension | map_comp | open |  |
| TauCeti.RelationalConfiguration | map_id | open |  |
| TauCeti.RelationalConfiguration | map_comp | open |  |
| TauCeti.RelationalConfiguration | comap_id | elab_error |  |
| TauCeti.RelationalConfiguration | comap_comp | elab_error |  |
| TauCeti.RelationalConfiguration | gc | elab_error |  |
| TauCeti.RelationalConfiguration | map_comap_le | elab_error |  |
| TauCeti.RelationalConfiguration | le_comap_map | elab_error |  |
| TauCeti.SkewAdjointCliffordSystem | map_id | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | map_comp | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_id | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_comp | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | gc | elab_error |  |
| TauCeti.SkewAdjointCliffordSystem | map_comap_le | elab_error |  |
| TauCeti.SkewAdjointCliffordSystem | le_comap_map | elab_error |  |
| TauCeti.SmoothEmbedding | map_id | derived |  |
| TauCeti.SmoothEmbedding | map_comp | derived |  |
| TauCeti.SmoothEmbedding | comap_id | derived |  |
| TauCeti.SmoothEmbedding | comap_comp | derived |  |
| TauCeti.SmoothEmbedding | gc | elab_error |  |
| TauCeti.SmoothEmbedding | map_comap_le | elab_error |  |
| TauCeti.SmoothEmbedding | le_comap_map | elab_error |  |
| TauCeti.SplitTitsSystem | comap_id | open |  |
| TauCeti.SplitTitsSystem | comap_comp | open |  |
| TauCeti.SquareZeroExtension | map_id | open |  |
| TauCeti.SquareZeroExtension | map_comp | open |  |
| TauCeti.StagedPartial | map_id | ext_simp |  |
| TauCeti.StagedPartial | map_comp | ext_simp |  |
| TauCeti.StagedPartial | comap_id | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | comap_comp | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | gc | elab_error |  |
| TauCeti.StagedPartial | map_comap_le | elab_error |  |
| TauCeti.StagedPartial | le_comap_map | elab_error |  |
| TauCeti.StarHomotopyEquiv | comp_assoc | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | id_comp | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | comp_id | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | inv_inv | present | TauCeti.StarHomotopyEquiv.symm_symm |
| TauCeti.StarHomotopyEquiv | inv_comp | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | inv_id | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | inv_comp_self | open |  |
| TauCeti.StarHomotopyEquiv | comp_inv_self | open |  |
| TauCeti.TopologicalGroupExtension | comap_id | open |  |
| TauCeti.TopologicalGroupExtension | comap_comp | open |  |
| TauCeti.TopologicalGroupExtension | gc | elab_error |  |
| TauCeti.TopologicalGroupExtension | map_comap_le | elab_error |  |
| TauCeti.TopologicalGroupExtension | le_comap_map | elab_error |  |
| TauCeti.TypeDStructure | map_id | derived | TauCeti.TypeDStructure.ext |
| TauCeti.TypeDStructure | map_comp | derived | TauCeti.TypeDStructure.ext |

## Sample for judgement

| # | Family | Law | Outcome | Statement |
| --- | --- | --- | --- | --- |
| 1 | StarHomotopyEquiv | id_comp | derived | `(StarHomotopyEquiv.trans ?f (StarHomotopyEquiv.refl _)) = ?f` |
| 2 | Comodule.Hom | lift_fst_snd | derived | `(Comodule.prodLift (Comodule.prodFst) (Comodule.prodSnd)) = (Comodule.Hom.id _ _ _)` |
| 3 | Forcing.CompletionMap | comap_id | derived | `(Forcing.CompletionMap.comp ?A (OrderHom.id) _ _) = ?A` |
| 4 | Huber.PairOfDefinition | comap_comp | derived | `(Huber.PairOfDefinition.comap ?A (RingHom.comp ?g ?f) _ _) = (Huber.PairOfDefinition.comap (Huber.PairOfDefinition.comap ?A ?g _ _) ?f _ _)` |
| 5 | ContinuousRep | comap_comp | derived | `(ContinuousRep.res ?A (ContinuousMonoidHom.comp ?g ?f)) = (ContinuousRep.res (ContinuousRep.res ?A ?g) ?f)` |
| 6 | CrossedSystem | comap_comp | derived | `(CrossedSystem.comap ?A (MonoidHom.comp ?g ?f)) = (CrossedSystem.comap (CrossedSystem.comap ?A ?g) ?f)` |
| 7 | ContinuationSystem | comap_id | derived | `(ContinuationSystem.comap ?A (OrderHom.id)) = ?A` |
| 8 | SkewAdjointCliffordSystem | comap_id | derived | `(SkewAdjointCliffordSystem.reindex ?A (Equiv.refl _)) = ?A` |
| 9 | AInfinityAlgebra | map_id | ext_simp | `(AInfinityAlgebra.map ?A (LinearEquiv.refl _ _)) = ?A` |
| 10 | GradedPairEquiv | inv_comp_self | ext_simp | `(GradedPairEquiv.trans ?f (GradedPairEquiv.symm ?f)) = (GradedPairEquiv.refl _)` |
| 11 | LinearHomotopyEquiv | comp_id | ext_simp | `(LinearHomotopyEquiv.trans (LinearHomotopyEquiv.refl _) ?f) = ?f` |
| 12 | AlgebraicGeometry.RigidifiedIso | comp_inv_self | ext_simp | `(AlgebraicGeometry.RigidifiedIso.trans (AlgebraicGeometry.RigidifiedIso.symm ?f) ?f) = (AlgebraicGeometry.RigidifiedIso.refl _)` |
| 13 | AInfinityAlgebra | map_comp | ext_simp | `(AInfinityAlgebra.map ?A (LinearEquiv.trans ?f ?g)) = (AInfinityAlgebra.map (AInfinityAlgebra.map ?A ?f) ?g)` |
| 14 | Comodule.Hom | desc_comp_inl | ext_simp | `(Comodule.Hom.comp (Comodule.prodDesc ?f ?g) (Comodule.prodInl)) = ?f` |
| 15 | FiberHomotopyEquiv | comp_inv_self | open | `(FiberHomotopyEquiv.trans (FiberHomotopyEquiv.symm ?f) ?f) = (FiberHomotopyEquiv.refl _)` |
| 16 | KnotCobordism | map_id | open | `(KnotCobordism.transConcordance ?A (SmoothEmbedding.Concordance.refl _)) = ?A` |
| 17 | GradedExactEquiv | comp_assoc | open | `(GradedExactEquiv.trans ?f (GradedExactEquiv.trans ?g ?h)) = (GradedExactEquiv.trans (GradedExactEquiv.trans ?f ?g) ?h)` |
| 18 | KnotCobordism | comap_id | open | `(SmoothEmbedding.Concordance.transKnotCobordism (SmoothEmbedding.Concordance.refl _) ?A) = ?A` |
| 19 | ExactEquiv | id_comp | open | `(ExactEquiv.trans ?f (ExactEquiv.refl _)) = ?f` |
| 20 | ProfiniteGroupExtension | map_id | open | `(ProfiniteGroupExtension.map ?A (ContinuousMulEquiv.refl _) _) = ?A` |
