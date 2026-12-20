# Tier 2 on the top families

40 families. The laws are the axioms of the API templates; the API entries are the
theorems of their derived blocks that use only the notations (what an instance gets for free):
for those, the question is whether the family's library already states them.

| Outcome | Axioms | API entries | Meaning |
| --- | --- | --- | --- |
| open | 58 | 151 | none of the tactics proves it: harder, or false (laws up to isomorphism) |
| derived | 60 | 48 | no lemma states it; `exact?` proves it from an extensionality lemma or by unfolding |
| present | 34 | 34 | a lemma states it (`exact?` finds it) |
| ext_simp | 14 | 21 | no lemma states it; `ext <;> simp` proves it |
| rfl | 8 | 19 | no lemma states it; `rfl` proves it |
| elab_error | 18 | 0 | the statement does not elaborate: the law does not apply (no order, wrong binder) |
| unfold_simp | 4 | 0 | no lemma states it; `simp` proves it once the family's operations are unfolded |
| simp_abel | 1 | 0 | no lemma states it; `simp` then `abel` proves it (after `ext` if it applies) |
| total | 197 | 273 | |

Axioms: 87 proved but stated by no lemma, in 27 families.
API entries: 88 proved but stated by no lemma, in 28 families.

An API entry is stated only where the axioms of its block hold, so for an entry every outcome but
`present` means the library lacks it: `open` ones need the template's proof from the axioms.

Tier 0 gaps: 87 confirmed, 0 refuted, 24 not tested (no law of the templates uses both operations); precision 100%.

| Family | Gap | Verdict | Outcomes of its laws |
| --- | --- | --- | --- |
| TauCeti.AInfinityAlgebra | map–act.comp | confirmed | ext_simp, ext_simp, ext_simp, open, open |
| TauCeti.AInfinityAlgebra | map–act.id | confirmed | ext_simp, ext_simp, open, open |
| TauCeti.AInfinityAlgebra | comap–act.comp | untested |  |
| TauCeti.AInfinityAlgebra | comap–act.id | untested |  |
| TauCeti.AInfinityAlgebra | map–comap | untested |  |
| TauCeti.AInfinityCategory | comap–act.comp | confirmed | open |
| TauCeti.AInfinityCategory | comap–act.id | confirmed | open |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp–id | confirmed | derived, derived, ext_simp, ext_simp, open, open, open |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inverse–comp | confirmed | ext_simp, ext_simp, derived, open, open, derived, ext_simp, ext_simp, ext_simp, ext_simp, open, open |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inverse–id | confirmed | ext_simp, ext_simp, open, open, derived, derived |
| TauCeti.CStarAction | map–act.comp | untested |  |
| TauCeti.CStarAction | map–act.id | untested |  |
| TauCeti.Comodule.Hom | projection–pairing | confirmed | derived, derived |
| TauCeti.Comodule.Hom | pairing–comp | confirmed | derived, derived |
| TauCeti.ContinuationSystem | comap–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.ContinuationSystem | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.ContinuousRep | map–act.comp | confirmed | open, open, open, open, open |
| TauCeti.ContinuousRep | map–act.id | confirmed | present, open, open, open |
| TauCeti.CospanDbl.Cospan | comp–id | confirmed | open, open |
| TauCeti.CrossedSystem | comap–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.CrossedSystem | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.CrossedSystem | map–comap | untested |  |
| TauCeti.DGHom | comp–id | confirmed | unfold_simp, unfold_simp |
| TauCeti.DGRightModuleCat | comap–act.comp | untested |  |
| TauCeti.DGTwistedObject | map–act.comp | confirmed | derived, derived, present, open, open |
| TauCeti.DGTwistedObject | map–act.id | confirmed | derived, present, open, open |
| TauCeti.Deformation.FramedLift | map–act.comp | untested |  |
| TauCeti.Deformation.FramedLift | map–act.id | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | tensor×–comp | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | tensor×–id | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | swap×–tensor× | untested |  |
| TauCeti.Diffeology.DSmoothEquiv | associator×–tensor× | untested |  |
| TauCeti.ExactEquiv | comp–id | confirmed | open, open, open, open |
| TauCeti.ExactEquiv | inverse–comp | confirmed | open, open, open |
| TauCeti.ExactEquiv | inverse–id | confirmed | open, open |
| TauCeti.FactorSet | comap–act.id | confirmed | rfl, present, open, open |
| TauCeti.FactorSet | map–comap | untested |  |
| TauCeti.FiberHomotopyEquiv | comp–id | confirmed | derived, derived, open, open, open |
| TauCeti.FiberHomotopyEquiv | inverse–comp | confirmed | open, open, derived |
| TauCeti.FiberHomotopyEquiv | inverse–id | confirmed | open, open, derived |
| TauCeti.Forcing.CompletionMap | map–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.Forcing.CompletionMap | map–act.id | confirmed | derived, present, open, open |
| TauCeti.Forcing.CompletionMap | comap–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.Forcing.CompletionMap | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.Forcing.CompletionMap | map–comap | untested |  |
| TauCeti.GTree | comap–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.GTree | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.GradedExactEquiv | comp–id | confirmed | open, open, open, open |
| TauCeti.GradedExactEquiv | inverse–comp | confirmed | open, open, open |
| TauCeti.GradedExactEquiv | inverse–id | confirmed | open, open |
| TauCeti.GradedObject.TwistingCocycle | comap–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.GradedObject.TwistingCocycle | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.GradedPairEquiv | comp–id | confirmed | derived, derived, ext_simp, ext_simp, open, open, open |
| TauCeti.GradedPairEquiv | inverse–comp | confirmed | ext_simp, ext_simp, derived, open, open, derived, ext_simp, ext_simp, ext_simp, ext_simp, open, open |
| TauCeti.GradedPairEquiv | inverse–id | confirmed | ext_simp, ext_simp, open, open, derived, derived |
| TauCeti.HasseSchmidtDerivation | map–act.id | confirmed | derived, derived, open, open |
| TauCeti.HasseSchmidtDerivation | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.HasseSchmidtDerivation | map–comap | untested |  |
| TauCeti.Huber.PairOfDefinition | map–act.id | confirmed | open, open, open, open |
| TauCeti.Huber.PairOfDefinition | comap–act.comp | confirmed | rfl, rfl, open, open, open |
| TauCeti.Huber.PairOfDefinition | comap–act.id | confirmed | rfl, present, open, open |
| TauCeti.Huber.PairOfDefinition | map–comap | confirmed | open |
| TauCeti.Isogeny | inverse–id | confirmed | open, open, open |
| TauCeti.KnotCobordism | inverse–comp | confirmed | open |
| TauCeti.KnotCobordism | map–act.comp | confirmed | open |
| TauCeti.KnotCobordism | map–act.id | confirmed | open |
| TauCeti.KnotCobordism | comap–act.comp | confirmed | open |
| TauCeti.KnotCobordism | comap–act.id | confirmed | open |
| TauCeti.LinearHomotopyEquiv | comp–id | confirmed | ext_simp, ext_simp, open, open, open |
| TauCeti.LinearHomotopyEquiv | inverse–comp | confirmed | open, open, derived |
| TauCeti.LinearHomotopyEquiv | inverse–id | confirmed | open, open, derived |
| TauCeti.LyndonLength | map–act.comp | untested |  |
| TauCeti.LyndonLength | map–act.id | untested |  |
| TauCeti.NormalCrystal | map–act.comp | confirmed | ext_simp, ext_simp, ext_simp, open, open |
| TauCeti.NormalCrystal | map–act.id | confirmed | ext_simp, ext_simp, open, open |
| TauCeti.PairColorSystem | map–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.PairColorSystem | map–act.id | confirmed | derived, present, open, open |
| TauCeti.PairColorSystem | map–comap | untested |  |
| TauCeti.ProfiniteGroupExtension | map–act.comp | confirmed | open |
| TauCeti.ProfiniteGroupExtension | map–act.id | confirmed | open |
| TauCeti.RelationalConfiguration | map–act.comp | confirmed | open |
| TauCeti.RelationalConfiguration | map–act.id | confirmed | open |
| TauCeti.SkewAdjointCliffordSystem | map–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.SkewAdjointCliffordSystem | map–act.id | confirmed | derived, present, open, open |
| TauCeti.SkewAdjointCliffordSystem | comap–act.comp | confirmed | derived, derived, rfl, open, open |
| TauCeti.SkewAdjointCliffordSystem | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.SkewAdjointCliffordSystem | map–comap | untested |  |
| TauCeti.SmoothEmbedding | copy–tensor× | untested |  |
| TauCeti.SmoothEmbedding | tensor×–id | untested |  |
| TauCeti.SmoothEmbedding | map–act.id | confirmed | derived, present, open, open |
| TauCeti.SmoothEmbedding | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.SmoothEmbedding | map–comap | confirmed | open |
| TauCeti.SplitTitsSystem | comap–act.comp | confirmed | open |
| TauCeti.SplitTitsSystem | comap–act.id | confirmed | open |
| TauCeti.SquareZeroExtension | map–act.comp | confirmed | open |
| TauCeti.SquareZeroExtension | map–act.id | confirmed | open |
| TauCeti.StagedPartial | map–act.comp | confirmed | ext_simp, ext_simp, ext_simp, open, open |
| TauCeti.StagedPartial | map–act.id | confirmed | ext_simp, ext_simp, open, open |
| TauCeti.StagedPartial | comap–act.comp | confirmed | derived, derived, derived, open, open |
| TauCeti.StagedPartial | comap–act.id | confirmed | derived, present, open, open |
| TauCeti.StagedPartial | map–comap | untested |  |
| TauCeti.StarHomotopyEquiv | comp–id | confirmed | derived, derived, open, open, open |
| TauCeti.StarHomotopyEquiv | inverse–comp | confirmed | open, open, derived |
| TauCeti.StarHomotopyEquiv | inverse–id | confirmed | open, open, derived |
| TauCeti.TopologicalGroupExtension | map–act.comp | confirmed | open |
| TauCeti.TopologicalGroupExtension | map–act.id | confirmed | open |
| TauCeti.TopologicalGroupExtension | comap–act.comp | confirmed | open |
| TauCeti.TopologicalGroupExtension | comap–act.id | confirmed | open |
| TauCeti.TopologicalGroupExtension | map–comap | untested |  |
| TauCeti.TypeDStructure | map–act.comp | confirmed | derived, derived, open, open, open |
| TauCeti.TypeDStructure | map–act.id | confirmed | derived, present, open, open |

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

| Family | Law | Kind | Outcome | Existing lemma |
| --- | --- | --- | --- | --- |
| TauCeti.AInfinityAlgebra | map_id | axiom | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_comp | axiom | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_map | entry | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_id' | entry | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_comp' | entry | ext_simp |  |
| TauCeti.AInfinityAlgebra | map_injective_of_retraction | entry | open |  |
| TauCeti.AInfinityAlgebra | map_surjective_of_section | entry | open |  |
| TauCeti.AInfinityCategory | comap_id | axiom | open |  |
| TauCeti.AInfinityCategory | comap_comp | axiom | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_assoc | axiom | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | id_comp | axiom | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_id | axiom | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp_self | axiom | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_inv_self | axiom | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_dual | axiom | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_comp | axiom | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | whisker_eq | entry | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | eq_whisker | entry | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_ite | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | ite_comp | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | left_inv_eq_right_inv | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_eq_of_comp_eq_id | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_eq_of_comp_eq_id' | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_inv | entry | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_id | entry | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp | entry | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp_cancel_left | entry | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_inv_cancel_left | entry | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_inv_cancel_right | entry | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_comp_cancel_right | entry | ext_simp |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | cancel_left | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | cancel_right | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | inv_inj | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | eq_inv_comp_iff | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | comp_inv_eq_iff | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_id | entry | derived |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_inj | entry | open |  |
| TauCeti.AlgebraicGeometry.RigidifiedIso | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.CStarAction | comap_id | axiom | present | TauCeti.CStarAction.comp_id |
| TauCeti.CStarAction | comap_comp | axiom | derived | TauCeti.CStarAction.ext |
| TauCeti.CStarAction | comap_comap | entry | present | TauCeti.CStarAction.comp_comp |
| TauCeti.CStarAction | comap_id' | entry | present | Function.id_def |
| TauCeti.CStarAction | comap_comp' | entry | rfl |  |
| TauCeti.CStarAction | comap_injective_of_section | entry | open |  |
| TauCeti.CStarAction | comap_surjective_of_retraction | entry | open |  |
| TauCeti.Comodule.Hom | comp_assoc | axiom | present | TauCeti.Comodule.Hom.comp_assoc |
| TauCeti.Comodule.Hom | id_comp | axiom | present | TauCeti.Comodule.Hom.id_comp |
| TauCeti.Comodule.Hom | comp_id | axiom | present | TauCeti.Comodule.Hom.comp_id |
| TauCeti.Comodule.Hom | add_comp | axiom | present | TauCeti.Comodule.Hom.add_comp |
| TauCeti.Comodule.Hom | comp_add | axiom | present | TauCeti.Comodule.Hom.comp_add |
| TauCeti.Comodule.Hom | fst_comp_lift | axiom | derived |  |
| TauCeti.Comodule.Hom | snd_comp_lift | axiom | derived |  |
| TauCeti.Comodule.Hom | hom_ext | axiom | open |  |
| TauCeti.Comodule.Hom | desc_comp_inl | axiom | ext_simp |  |
| TauCeti.Comodule.Hom | desc_comp_inr | axiom | ext_simp |  |
| TauCeti.Comodule.Hom | hom_ext' | axiom | open |  |
| TauCeti.Comodule.Hom | zero_comp | axiom | present | TauCeti.Comodule.Hom.zero_comp |
| TauCeti.Comodule.Hom | comp_zero | axiom | present | TauCeti.Comodule.Hom.comp_zero |
| TauCeti.Comodule.Hom | fst_comp_inl | axiom | derived |  |
| TauCeti.Comodule.Hom | snd_comp_inl | axiom | rfl |  |
| TauCeti.Comodule.Hom | fst_comp_inr | axiom | rfl |  |
| TauCeti.Comodule.Hom | snd_comp_inr | axiom | derived |  |
| TauCeti.Comodule.Hom | inl_comp_fst_add_inr_comp_snd | axiom | open |  |
| TauCeti.Comodule.Hom | whisker_eq | entry | derived |  |
| TauCeti.Comodule.Hom | eq_whisker | entry | derived |  |
| TauCeti.Comodule.Hom | comp_ite | entry | open |  |
| TauCeti.Comodule.Hom | ite_comp | entry | open |  |
| TauCeti.Comodule.Hom | left_inv_eq_right_inv | entry | open |  |
| TauCeti.Comodule.Hom | neg_comp | entry | open |  |
| TauCeti.Comodule.Hom | comp_neg | entry | open |  |
| TauCeti.Comodule.Hom | sub_comp | entry | open |  |
| TauCeti.Comodule.Hom | comp_sub | entry | open |  |
| TauCeti.Comodule.Hom | nsmul_comp | entry | open |  |
| TauCeti.Comodule.Hom | comp_nsmul | entry | open |  |
| TauCeti.Comodule.Hom | zsmul_comp | entry | open |  |
| TauCeti.Comodule.Hom | comp_zsmul | entry | open |  |
| TauCeti.Comodule.Hom | sum_comp | entry | open |  |
| TauCeti.Comodule.Hom | comp_sum | entry | open |  |
| TauCeti.ContinuationSystem | comap_id | axiom | derived | Function.comp |
| TauCeti.ContinuationSystem | comap_comp | axiom | derived | Function.comp |
| TauCeti.ContinuationSystem | comap_comap | entry | derived | Function.comp |
| TauCeti.ContinuationSystem | comap_id' | entry | present | Function.id_def |
| TauCeti.ContinuationSystem | comap_comp' | entry | rfl |  |
| TauCeti.ContinuationSystem | comap_injective_of_section | entry | open |  |
| TauCeti.ContinuationSystem | comap_surjective_of_retraction | entry | open |  |
| TauCeti.ContinuousRep | map_id | axiom | present | TauCeti.ContinuousRep.eq_descend_of_res_eq |
| TauCeti.ContinuousRep | map_comp | axiom | open |  |
| TauCeti.ContinuousRep | comap_id | axiom | present | TauCeti.ContinuousRep.res_id |
| TauCeti.ContinuousRep | comap_comp | axiom | derived | TauCeti.ContinuousRep.ext |
| TauCeti.ContinuousRep | gc_map_comap | axiom | elab_error |  |
| TauCeti.ContinuousRep | map_inf_comap | axiom | elab_error |  |
| TauCeti.ContinuousRep | map_map | entry | open |  |
| TauCeti.ContinuousRep | comap_comap | entry | present | TauCeti.ContinuousRep.res_res |
| TauCeti.ContinuousRep | map_id' | entry | open |  |
| TauCeti.ContinuousRep | map_comp' | entry | open |  |
| TauCeti.ContinuousRep | comap_id' | entry | present | Function.id_def |
| TauCeti.ContinuousRep | comap_comp' | entry | rfl |  |
| TauCeti.ContinuousRep | map_injective_of_retraction | entry | open |  |
| TauCeti.ContinuousRep | map_surjective_of_section | entry | open |  |
| TauCeti.ContinuousRep | comap_injective_of_section | entry | open |  |
| TauCeti.ContinuousRep | comap_surjective_of_retraction | entry | open |  |
| TauCeti.CospanDbl.Cospan | comp_assoc | axiom | open |  |
| TauCeti.CospanDbl.Cospan | id_comp | axiom | open |  |
| TauCeti.CospanDbl.Cospan | comp_id | axiom | open |  |
| TauCeti.CrossedSystem | map_id | axiom | present | TauCeti.CrossedSystem.map_refl |
| TauCeti.CrossedSystem | map_comp | axiom | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_id | axiom | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_comp | axiom | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | map_map | entry | present | TauCeti.CrossedSystem.map_trans |
| TauCeti.CrossedSystem | map_id' | entry | present | Function.id_def |
| TauCeti.CrossedSystem | map_comp' | entry | rfl |  |
| TauCeti.CrossedSystem | map_injective_of_retraction | entry | open |  |
| TauCeti.CrossedSystem | map_surjective_of_section | entry | open |  |
| TauCeti.CrossedSystem | comap_comap | entry | derived | TauCeti.CrossedSystem.ext |
| TauCeti.CrossedSystem | comap_id' | entry | present | Function.id_def |
| TauCeti.CrossedSystem | comap_comp' | entry | rfl |  |
| TauCeti.CrossedSystem | comap_injective_of_section | entry | open |  |
| TauCeti.CrossedSystem | comap_surjective_of_retraction | entry | open |  |
| TauCeti.DGHom | comp_assoc | axiom | open |  |
| TauCeti.DGHom | id_comp | axiom | unfold_simp |  |
| TauCeti.DGHom | comp_id | axiom | unfold_simp |  |
| TauCeti.DGHom | add_comp | axiom | present | TauCeti.dgCompZero_add |
| TauCeti.DGHom | comp_add | axiom | present | TauCeti.add_dgCompZero |
| TauCeti.DGHom | zero_comp | axiom | unfold_simp |  |
| TauCeti.DGHom | comp_zero | axiom | unfold_simp |  |
| TauCeti.DGHom | neg_comp | entry | open |  |
| TauCeti.DGHom | comp_neg | entry | open |  |
| TauCeti.DGHom | sub_comp | entry | open |  |
| TauCeti.DGHom | comp_sub | entry | open |  |
| TauCeti.DGHom | nsmul_comp | entry | open |  |
| TauCeti.DGHom | comp_nsmul | entry | open |  |
| TauCeti.DGHom | zsmul_comp | entry | open |  |
| TauCeti.DGHom | comp_zsmul | entry | open |  |
| TauCeti.DGHom | sum_comp | entry | open |  |
| TauCeti.DGHom | comp_sum | entry | open |  |
| TauCeti.DGRightModuleCat | gc_map_comap | axiom | elab_error |  |
| TauCeti.DGRightModuleCat | map_inf_comap | axiom | elab_error |  |
| TauCeti.DGTwistedObject | map_id | axiom | derived | Function.comp |
| TauCeti.DGTwistedObject | map_comp | axiom | derived | Function.comp |
| TauCeti.DGTwistedObject | map_map | entry | derived | Function.comp |
| TauCeti.DGTwistedObject | map_id' | entry | present | Function.id_def |
| TauCeti.DGTwistedObject | map_comp' | entry | present | Function.comp_def |
| TauCeti.DGTwistedObject | map_injective_of_retraction | entry | open |  |
| TauCeti.DGTwistedObject | map_surjective_of_section | entry | open |  |
| TauCeti.Deformation.FramedLift | comap_id | axiom | present | TauCeti.Deformation.FramedLift.comapFrame_id |
| TauCeti.Deformation.FramedLift | comap_comp | axiom | present | TauCeti.Deformation.FramedLift.comapFrame_comp |
| TauCeti.Deformation.FramedLift | comap_comap | entry | present | TauCeti.Deformation.FramedLift.comapFrame_comp |
| TauCeti.Deformation.FramedLift | comap_id' | entry | derived |  |
| TauCeti.Deformation.FramedLift | comap_comp' | entry | derived |  |
| TauCeti.Deformation.FramedLift | comap_injective_of_section | entry | open |  |
| TauCeti.Deformation.FramedLift | comap_surjective_of_retraction | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | comp_assoc | axiom | derived | TauCeti.Diffeology.DSmoothEquiv.ext |
| TauCeti.Diffeology.DSmoothEquiv | id_comp | axiom | present | TauCeti.Diffeology.DSmoothEquiv.trans_refl |
| TauCeti.Diffeology.DSmoothEquiv | comp_id | axiom | present | TauCeti.Diffeology.DSmoothEquiv.refl_trans |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp_self | axiom | present | TauCeti.Diffeology.DSmoothEquiv.self_trans_symm |
| TauCeti.Diffeology.DSmoothEquiv | comp_inv_self | axiom | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans_self |
| TauCeti.Diffeology.DSmoothEquiv | dual_dual | axiom | present | TauCeti.Diffeology.DSmoothEquiv.symm_symm |
| TauCeti.Diffeology.DSmoothEquiv | dual_comp | axiom | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans |
| TauCeti.Diffeology.DSmoothEquiv | hom_ext | axiom | open |  |
| TauCeti.Diffeology.DSmoothEquiv | whisker_eq | entry | derived | TauCeti.Diffeology.DSmoothEquiv.ext |
| TauCeti.Diffeology.DSmoothEquiv | eq_whisker | entry | derived | TauCeti.Diffeology.DSmoothEquiv.ext |
| TauCeti.Diffeology.DSmoothEquiv | comp_ite | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | ite_comp | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | left_inv_eq_right_inv | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | inv_eq_of_comp_eq_id | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | inv_eq_of_comp_eq_id' | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | inv_inv | entry | present | TauCeti.Diffeology.DSmoothEquiv.symm_symm |
| TauCeti.Diffeology.DSmoothEquiv | inv_id | entry | present | TauCeti.Diffeology.DSmoothEquiv.symm_refl |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp | entry | present | TauCeti.Diffeology.DSmoothEquiv.symm_trans |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp_cancel_left | entry | ext_simp |  |
| TauCeti.Diffeology.DSmoothEquiv | comp_inv_cancel_left | entry | ext_simp |  |
| TauCeti.Diffeology.DSmoothEquiv | comp_inv_cancel_right | entry | ext_simp |  |
| TauCeti.Diffeology.DSmoothEquiv | inv_comp_cancel_right | entry | ext_simp |  |
| TauCeti.Diffeology.DSmoothEquiv | cancel_left | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | cancel_right | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | inv_inj | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | eq_inv_comp_iff | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | comp_inv_eq_iff | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | dual_id | entry | present | TauCeti.Diffeology.DSmoothEquiv.symm_refl |
| TauCeti.Diffeology.DSmoothEquiv | dual_inj | entry | open |  |
| TauCeti.Diffeology.DSmoothEquiv | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.ExactEquiv | comp_assoc | axiom | open |  |
| TauCeti.ExactEquiv | id_comp | axiom | open |  |
| TauCeti.ExactEquiv | comp_id | axiom | open |  |
| TauCeti.ExactEquiv | inv_comp_self | axiom | open |  |
| TauCeti.ExactEquiv | comp_inv_self | axiom | open |  |
| TauCeti.ExactEquiv | dual_dual | axiom | present | TauCeti.ExactEquiv.symm_symm |
| TauCeti.ExactEquiv | dual_comp | axiom | open |  |
| TauCeti.FactorSet | map_id | axiom | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | map_comp | axiom | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | comap_id | axiom | rfl |  |
| TauCeti.FactorSet | comap_comp | axiom | rfl |  |
| TauCeti.FactorSet | map_map | entry | derived | TauCeti.FactorSet.ext |
| TauCeti.FactorSet | map_id' | entry | present | Function.id_def |
| TauCeti.FactorSet | map_comp' | entry | rfl |  |
| TauCeti.FactorSet | map_injective_of_retraction | entry | open |  |
| TauCeti.FactorSet | map_surjective_of_section | entry | open |  |
| TauCeti.FactorSet | comap_comap | entry | rfl |  |
| TauCeti.FactorSet | comap_id' | entry | present | Function.id_def |
| TauCeti.FactorSet | comap_comp' | entry | open |  |
| TauCeti.FactorSet | comap_injective_of_section | entry | open |  |
| TauCeti.FactorSet | comap_surjective_of_retraction | entry | open |  |
| TauCeti.FiberHomotopyEquiv | comp_assoc | axiom | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | id_comp | axiom | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | comp_id | axiom | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | inv_comp_self | axiom | open |  |
| TauCeti.FiberHomotopyEquiv | comp_inv_self | axiom | open |  |
| TauCeti.FiberHomotopyEquiv | dual_dual | axiom | present | TauCeti.FiberHomotopyEquiv.symm_symm |
| TauCeti.FiberHomotopyEquiv | dual_comp | axiom | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | whisker_eq | entry | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | eq_whisker | entry | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | comp_ite | entry | open |  |
| TauCeti.FiberHomotopyEquiv | ite_comp | entry | open |  |
| TauCeti.FiberHomotopyEquiv | left_inv_eq_right_inv | entry | open |  |
| TauCeti.FiberHomotopyEquiv | dual_id | entry | derived | Function.comp |
| TauCeti.FiberHomotopyEquiv | dual_inj | entry | open |  |
| TauCeti.FiberHomotopyEquiv | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.Forcing.CompletionMap | map_id | axiom | derived |  |
| TauCeti.Forcing.CompletionMap | map_comp | axiom | derived |  |
| TauCeti.Forcing.CompletionMap | comap_id | axiom | derived |  |
| TauCeti.Forcing.CompletionMap | comap_comp | axiom | derived |  |
| TauCeti.Forcing.CompletionMap | map_map | entry | derived |  |
| TauCeti.Forcing.CompletionMap | map_id' | entry | present | Function.id_def |
| TauCeti.Forcing.CompletionMap | map_comp' | entry | rfl |  |
| TauCeti.Forcing.CompletionMap | map_injective_of_retraction | entry | open |  |
| TauCeti.Forcing.CompletionMap | map_surjective_of_section | entry | open |  |
| TauCeti.Forcing.CompletionMap | comap_comap | entry | derived |  |
| TauCeti.Forcing.CompletionMap | comap_id' | entry | present | Function.id_def |
| TauCeti.Forcing.CompletionMap | comap_comp' | entry | rfl |  |
| TauCeti.Forcing.CompletionMap | comap_injective_of_section | entry | open |  |
| TauCeti.Forcing.CompletionMap | comap_surjective_of_retraction | entry | open |  |
| TauCeti.GTree | comap_id | axiom | derived | Function.comp |
| TauCeti.GTree | comap_comp | axiom | derived | Function.comp |
| TauCeti.GTree | comap_comap | entry | derived | Function.comp |
| TauCeti.GTree | comap_id' | entry | present | Function.id_def |
| TauCeti.GTree | comap_comp' | entry | rfl |  |
| TauCeti.GTree | comap_injective_of_section | entry | open |  |
| TauCeti.GTree | comap_surjective_of_retraction | entry | open |  |
| TauCeti.GradedExactEquiv | comp_assoc | axiom | open |  |
| TauCeti.GradedExactEquiv | id_comp | axiom | open |  |
| TauCeti.GradedExactEquiv | comp_id | axiom | open |  |
| TauCeti.GradedExactEquiv | inv_comp_self | axiom | open |  |
| TauCeti.GradedExactEquiv | comp_inv_self | axiom | open |  |
| TauCeti.GradedExactEquiv | dual_dual | axiom | open |  |
| TauCeti.GradedExactEquiv | dual_comp | axiom | open |  |
| TauCeti.GradedObject.TwistingCocycle | comap_id | axiom | derived |  |
| TauCeti.GradedObject.TwistingCocycle | comap_comp | axiom | derived |  |
| TauCeti.GradedObject.TwistingCocycle | comap_comap | entry | derived |  |
| TauCeti.GradedObject.TwistingCocycle | comap_id' | entry | present | Function.id_def |
| TauCeti.GradedObject.TwistingCocycle | comap_comp' | entry | rfl |  |
| TauCeti.GradedObject.TwistingCocycle | comap_injective_of_section | entry | open |  |
| TauCeti.GradedObject.TwistingCocycle | comap_surjective_of_retraction | entry | open |  |
| TauCeti.GradedPairEquiv | comp_assoc | axiom | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | id_comp | axiom | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | comp_id | axiom | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_comp_self | axiom | ext_simp |  |
| TauCeti.GradedPairEquiv | comp_inv_self | axiom | ext_simp |  |
| TauCeti.GradedPairEquiv | dual_dual | axiom | present | TauCeti.GradedPairEquiv.symm_symm |
| TauCeti.GradedPairEquiv | dual_comp | axiom | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | whisker_eq | entry | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | eq_whisker | entry | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | comp_ite | entry | open |  |
| TauCeti.GradedPairEquiv | ite_comp | entry | open |  |
| TauCeti.GradedPairEquiv | left_inv_eq_right_inv | entry | open |  |
| TauCeti.GradedPairEquiv | inv_eq_of_comp_eq_id | entry | open |  |
| TauCeti.GradedPairEquiv | inv_eq_of_comp_eq_id' | entry | open |  |
| TauCeti.GradedPairEquiv | inv_inv | entry | present | TauCeti.GradedPairEquiv.symm_symm |
| TauCeti.GradedPairEquiv | inv_id | entry | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_comp | entry | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | inv_comp_cancel_left | entry | ext_simp |  |
| TauCeti.GradedPairEquiv | comp_inv_cancel_left | entry | ext_simp |  |
| TauCeti.GradedPairEquiv | comp_inv_cancel_right | entry | ext_simp |  |
| TauCeti.GradedPairEquiv | inv_comp_cancel_right | entry | ext_simp |  |
| TauCeti.GradedPairEquiv | cancel_left | entry | open |  |
| TauCeti.GradedPairEquiv | cancel_right | entry | open |  |
| TauCeti.GradedPairEquiv | inv_inj | entry | open |  |
| TauCeti.GradedPairEquiv | eq_inv_comp_iff | entry | open |  |
| TauCeti.GradedPairEquiv | comp_inv_eq_iff | entry | open |  |
| TauCeti.GradedPairEquiv | dual_id | entry | derived | TauCeti.GradedPairEquiv.ext |
| TauCeti.GradedPairEquiv | dual_inj | entry | open |  |
| TauCeti.GradedPairEquiv | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.HasseSchmidtDerivation | map_id | axiom | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | map_comp | axiom | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_id | axiom | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_comp | axiom | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | gc_map_comap | axiom | elab_error |  |
| TauCeti.HasseSchmidtDerivation | map_inf_comap | axiom | elab_error |  |
| TauCeti.HasseSchmidtDerivation | map_map | entry | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | comap_comap | entry | derived | TauCeti.HasseSchmidtDerivation.ext |
| TauCeti.HasseSchmidtDerivation | map_id' | entry | derived |  |
| TauCeti.HasseSchmidtDerivation | map_comp' | entry | derived |  |
| TauCeti.HasseSchmidtDerivation | comap_id' | entry | present | Function.id_def |
| TauCeti.HasseSchmidtDerivation | comap_comp' | entry | rfl |  |
| TauCeti.HasseSchmidtDerivation | map_injective_of_retraction | entry | open |  |
| TauCeti.HasseSchmidtDerivation | map_surjective_of_section | entry | open |  |
| TauCeti.HasseSchmidtDerivation | comap_injective_of_section | entry | open |  |
| TauCeti.HasseSchmidtDerivation | comap_surjective_of_retraction | entry | open |  |
| TauCeti.Huber.PairOfDefinition | map_id | axiom | open |  |
| TauCeti.Huber.PairOfDefinition | map_comp | axiom | open |  |
| TauCeti.Huber.PairOfDefinition | comap_id | axiom | rfl |  |
| TauCeti.Huber.PairOfDefinition | comap_comp | axiom | rfl |  |
| TauCeti.Huber.PairOfDefinition | gc_map_comap | axiom | open |  |
| TauCeti.Huber.PairOfDefinition | map_inf_comap | axiom | elab_error |  |
| TauCeti.Huber.PairOfDefinition | map_map | entry | open |  |
| TauCeti.Huber.PairOfDefinition | comap_comap | entry | rfl |  |
| TauCeti.Huber.PairOfDefinition | map_id' | entry | open |  |
| TauCeti.Huber.PairOfDefinition | map_comp' | entry | open |  |
| TauCeti.Huber.PairOfDefinition | comap_id' | entry | present | Function.id_def |
| TauCeti.Huber.PairOfDefinition | comap_comp' | entry | open |  |
| TauCeti.Huber.PairOfDefinition | map_injective_of_retraction | entry | open |  |
| TauCeti.Huber.PairOfDefinition | map_surjective_of_section | entry | open |  |
| TauCeti.Huber.PairOfDefinition | comap_injective_of_section | entry | open |  |
| TauCeti.Huber.PairOfDefinition | comap_surjective_of_retraction | entry | open |  |
| TauCeti.Isogeny | comp_assoc | axiom | present | TauCeti.Isogeny.comp_assoc |
| TauCeti.Isogeny | id_comp | axiom | present | TauCeti.Isogeny.id_comp |
| TauCeti.Isogeny | comp_id | axiom | present | TauCeti.Isogeny.comp_id |
| TauCeti.Isogeny | inv_comp_self | axiom | open |  |
| TauCeti.Isogeny | comp_inv_self | axiom | open |  |
| TauCeti.Isogeny | dual_dual | axiom | present | TauCeti.Isogeny.dual_dual |
| TauCeti.Isogeny | dual_comp | axiom | present | TauCeti.Isogeny.dual_comp_dual |
| TauCeti.Isogeny | add_comp | axiom | open |  |
| TauCeti.Isogeny | comp_add | axiom | open |  |
| TauCeti.Isogeny | zero_comp | axiom | elab_error |  |
| TauCeti.Isogeny | comp_zero | axiom | elab_error |  |
| TauCeti.Isogeny | whisker_eq | entry | derived |  |
| TauCeti.Isogeny | eq_whisker | entry | derived |  |
| TauCeti.Isogeny | comp_ite | entry | open |  |
| TauCeti.Isogeny | ite_comp | entry | open |  |
| TauCeti.Isogeny | left_inv_eq_right_inv | entry | open |  |
| TauCeti.Isogeny | dual_id | entry | open |  |
| TauCeti.Isogeny | dual_inj | entry | open |  |
| TauCeti.Isogeny | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.KnotCobordism | comp_assoc | axiom | open |  |
| TauCeti.KnotCobordism | dual_dual | axiom | present | TauCeti.KnotCobordism.symm_symm |
| TauCeti.KnotCobordism | dual_comp | axiom | open |  |
| TauCeti.KnotCobordism | add_comp | axiom | open |  |
| TauCeti.KnotCobordism | comp_add | axiom | open |  |
| TauCeti.KnotCobordism | zero_comp | axiom | elab_error |  |
| TauCeti.KnotCobordism | comp_zero | axiom | elab_error |  |
| TauCeti.KnotCobordism | map_id | axiom | open |  |
| TauCeti.KnotCobordism | map_comp | axiom | open |  |
| TauCeti.KnotCobordism | comap_id | axiom | open |  |
| TauCeti.KnotCobordism | comap_comp | axiom | open |  |
| TauCeti.KnotCobordism | gc_map_comap | axiom | elab_error |  |
| TauCeti.KnotCobordism | map_inf_comap | axiom | elab_error |  |
| TauCeti.LinearHomotopyEquiv | comp_assoc | axiom | simp_abel |  |
| TauCeti.LinearHomotopyEquiv | id_comp | axiom | ext_simp |  |
| TauCeti.LinearHomotopyEquiv | comp_id | axiom | ext_simp |  |
| TauCeti.LinearHomotopyEquiv | inv_comp_self | axiom | open |  |
| TauCeti.LinearHomotopyEquiv | comp_inv_self | axiom | open |  |
| TauCeti.LinearHomotopyEquiv | dual_dual | axiom | present | TauCeti.LinearHomotopyEquiv.symm_symm |
| TauCeti.LinearHomotopyEquiv | dual_comp | axiom | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LinearHomotopyEquiv | whisker_eq | entry | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LinearHomotopyEquiv | eq_whisker | entry | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LinearHomotopyEquiv | comp_ite | entry | open |  |
| TauCeti.LinearHomotopyEquiv | ite_comp | entry | open |  |
| TauCeti.LinearHomotopyEquiv | left_inv_eq_right_inv | entry | open |  |
| TauCeti.LinearHomotopyEquiv | dual_id | entry | derived | TauCeti.LinearHomotopyEquiv.ext |
| TauCeti.LinearHomotopyEquiv | dual_inj | entry | open |  |
| TauCeti.LinearHomotopyEquiv | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.LyndonLength | comap_id | axiom | rfl |  |
| TauCeti.LyndonLength | comap_comp | axiom | rfl |  |
| TauCeti.LyndonLength | comap_comap | entry | rfl |  |
| TauCeti.LyndonLength | comap_id' | entry | present | Function.id_def |
| TauCeti.LyndonLength | comap_comp' | entry | rfl |  |
| TauCeti.LyndonLength | comap_injective_of_section | entry | open |  |
| TauCeti.LyndonLength | comap_surjective_of_retraction | entry | open |  |
| TauCeti.NormalCrystal | map_id | axiom | ext_simp |  |
| TauCeti.NormalCrystal | map_comp | axiom | ext_simp |  |
| TauCeti.NormalCrystal | map_map | entry | ext_simp |  |
| TauCeti.NormalCrystal | map_id' | entry | ext_simp |  |
| TauCeti.NormalCrystal | map_comp' | entry | ext_simp |  |
| TauCeti.NormalCrystal | map_injective_of_retraction | entry | open |  |
| TauCeti.NormalCrystal | map_surjective_of_section | entry | open |  |
| TauCeti.PairColorSystem | map_id | axiom | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | map_comp | axiom | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | comap_id | axiom | present | TauCeti.PairColorSystem.comap_refl |
| TauCeti.PairColorSystem | comap_comp | axiom | present | TauCeti.PairColorSystem.comap_comap |
| TauCeti.PairColorSystem | map_map | entry | derived | TauCeti.PairColorSystem.ext |
| TauCeti.PairColorSystem | map_id' | entry | present | Function.id_def |
| TauCeti.PairColorSystem | map_comp' | entry | rfl |  |
| TauCeti.PairColorSystem | map_injective_of_retraction | entry | open |  |
| TauCeti.PairColorSystem | map_surjective_of_section | entry | open |  |
| TauCeti.PairColorSystem | comap_comap | entry | present | TauCeti.PairColorSystem.comap_comap |
| TauCeti.PairColorSystem | comap_id' | entry | present | Function.id_def |
| TauCeti.PairColorSystem | comap_comp' | entry | rfl |  |
| TauCeti.PairColorSystem | comap_injective_of_section | entry | open |  |
| TauCeti.PairColorSystem | comap_surjective_of_retraction | entry | open |  |
| TauCeti.ProfiniteGroupExtension | map_id | axiom | open |  |
| TauCeti.ProfiniteGroupExtension | map_comp | axiom | open |  |
| TauCeti.RelationalConfiguration | map_id | axiom | open |  |
| TauCeti.RelationalConfiguration | map_comp | axiom | open |  |
| TauCeti.RelationalConfiguration | comap_id | axiom | elab_error |  |
| TauCeti.RelationalConfiguration | comap_comp | axiom | elab_error |  |
| TauCeti.SkewAdjointCliffordSystem | map_id | axiom | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | map_comp | axiom | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_id | axiom | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_comp | axiom | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | map_map | entry | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | map_id' | entry | present | Function.id_def |
| TauCeti.SkewAdjointCliffordSystem | map_comp' | entry | rfl |  |
| TauCeti.SkewAdjointCliffordSystem | map_injective_of_retraction | entry | open |  |
| TauCeti.SkewAdjointCliffordSystem | map_surjective_of_section | entry | open |  |
| TauCeti.SkewAdjointCliffordSystem | comap_comap | entry | derived | TauCeti.SkewAdjointCliffordSystem.ext |
| TauCeti.SkewAdjointCliffordSystem | comap_id' | entry | present | Function.id_def |
| TauCeti.SkewAdjointCliffordSystem | comap_comp' | entry | rfl |  |
| TauCeti.SkewAdjointCliffordSystem | comap_injective_of_section | entry | open |  |
| TauCeti.SkewAdjointCliffordSystem | comap_surjective_of_retraction | entry | open |  |
| TauCeti.SmoothEmbedding | map_id | axiom | derived |  |
| TauCeti.SmoothEmbedding | map_comp | axiom | derived |  |
| TauCeti.SmoothEmbedding | comap_id | axiom | derived |  |
| TauCeti.SmoothEmbedding | comap_comp | axiom | derived |  |
| TauCeti.SmoothEmbedding | gc_map_comap | axiom | open |  |
| TauCeti.SmoothEmbedding | map_inf_comap | axiom | elab_error |  |
| TauCeti.SmoothEmbedding | map_map | entry | derived |  |
| TauCeti.SmoothEmbedding | comap_comap | entry | derived |  |
| TauCeti.SmoothEmbedding | map_id' | entry | present | Function.id_def |
| TauCeti.SmoothEmbedding | map_comp' | entry | open |  |
| TauCeti.SmoothEmbedding | comap_id' | entry | present | Function.id_def |
| TauCeti.SmoothEmbedding | comap_comp' | entry | open |  |
| TauCeti.SmoothEmbedding | map_injective_of_retraction | entry | open |  |
| TauCeti.SmoothEmbedding | map_surjective_of_section | entry | open |  |
| TauCeti.SmoothEmbedding | comap_injective_of_section | entry | open |  |
| TauCeti.SmoothEmbedding | comap_surjective_of_retraction | entry | open |  |
| TauCeti.SplitTitsSystem | comap_id | axiom | open |  |
| TauCeti.SplitTitsSystem | comap_comp | axiom | open |  |
| TauCeti.SquareZeroExtension | map_id | axiom | open |  |
| TauCeti.SquareZeroExtension | map_comp | axiom | open |  |
| TauCeti.StagedPartial | map_id | axiom | ext_simp |  |
| TauCeti.StagedPartial | map_comp | axiom | ext_simp |  |
| TauCeti.StagedPartial | comap_id | axiom | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | comap_comp | axiom | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | gc_map_comap | axiom | elab_error |  |
| TauCeti.StagedPartial | map_inf_comap | axiom | elab_error |  |
| TauCeti.StagedPartial | map_map | entry | ext_simp |  |
| TauCeti.StagedPartial | comap_comap | entry | derived | TauCeti.StagedPartial.ext |
| TauCeti.StagedPartial | map_id' | entry | ext_simp |  |
| TauCeti.StagedPartial | map_comp' | entry | ext_simp |  |
| TauCeti.StagedPartial | comap_id' | entry | present | Function.id_def |
| TauCeti.StagedPartial | comap_comp' | entry | derived |  |
| TauCeti.StagedPartial | map_injective_of_retraction | entry | open |  |
| TauCeti.StagedPartial | map_surjective_of_section | entry | open |  |
| TauCeti.StagedPartial | comap_injective_of_section | entry | open |  |
| TauCeti.StagedPartial | comap_surjective_of_retraction | entry | open |  |
| TauCeti.StarHomotopyEquiv | comp_assoc | axiom | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | id_comp | axiom | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | comp_id | axiom | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | inv_comp_self | axiom | open |  |
| TauCeti.StarHomotopyEquiv | comp_inv_self | axiom | open |  |
| TauCeti.StarHomotopyEquiv | dual_dual | axiom | present | TauCeti.StarHomotopyEquiv.symm_symm |
| TauCeti.StarHomotopyEquiv | dual_comp | axiom | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | whisker_eq | entry | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | eq_whisker | entry | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | comp_ite | entry | open |  |
| TauCeti.StarHomotopyEquiv | ite_comp | entry | open |  |
| TauCeti.StarHomotopyEquiv | left_inv_eq_right_inv | entry | open |  |
| TauCeti.StarHomotopyEquiv | dual_id | entry | derived | TauCeti.StarHomotopyEquiv.ext |
| TauCeti.StarHomotopyEquiv | dual_inj | entry | open |  |
| TauCeti.StarHomotopyEquiv | dual_eq_iff_eq_dual | entry | open |  |
| TauCeti.TopologicalGroupExtension | map_id | axiom | open |  |
| TauCeti.TopologicalGroupExtension | map_comp | axiom | open |  |
| TauCeti.TopologicalGroupExtension | comap_id | axiom | open |  |
| TauCeti.TopologicalGroupExtension | comap_comp | axiom | open |  |
| TauCeti.TypeDStructure | map_id | axiom | derived | TauCeti.TypeDStructure.ext |
| TauCeti.TypeDStructure | map_comp | axiom | derived | TauCeti.TypeDStructure.ext |
| TauCeti.TypeDStructure | map_map | entry | derived | TauCeti.TypeDStructure.ext |
| TauCeti.TypeDStructure | map_id' | entry | present | Function.id_def |
| TauCeti.TypeDStructure | map_comp' | entry | open |  |
| TauCeti.TypeDStructure | map_injective_of_retraction | entry | open |  |
| TauCeti.TypeDStructure | map_surjective_of_section | entry | open |  |
