import Mathlib.Probability.Independence.Conditional

/-!
# Example: the graphoid template instantiated for `ProbabilityTheory.CondIndep`

Generated from `StructureTemplates/Graphoid.lean`: the variables are the sub-σ-algebras of the
ambient one (`Set.Iic mΩ`, whose `⊔` is the join of σ-algebras), and `Iₜ X Y Z` is
`CondIndep Z X Y _ μ`. Symmetry and decomposition are Mathlib's lemmas (`CondIndep.symm`,
`condIndep_of_condIndep_of_le_right`); triviality is stated in Mathlib for functions only
(`condIndepFun_of_measurable_left`), and follows for σ-algebras by taking the identity map.
Mathlib has neither weak union nor contraction (their proofs need the characterization of
`X ⊥ Y | Z` by `μ⟦A | Z ⊔ Y⟧ = μ⟦A | Z⟧` for `A ∈ X`, which Mathlib lacks too), so those blocks are
dropped with their derived parts, and so is intersection, which conditional independence does not
satisfy in general. Every other line is the template's, unchanged, but the `variable` line, which
writes the type of the variables out: a `variable` command elaborates a local notation that names
section variables (`Varₜ` names `mΩ`) to `sorry`, silently.
-/

namespace StructureTemplate.Examples.CondIndepGraphoid

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ]

/-! ## Signature -/

local notation "Varₜ" => Set.Iic mΩ
local notation "Iₜ " X:max Y:max Z:max =>
  CondIndep (Subtype.val (Z : Varₜ)) (Subtype.val (X : Varₜ)) (Subtype.val (Y : Varₜ))
    (Subtype.property (Z : Varₜ)) μ

/-! ## Axioms: symmetry and decomposition -/

/-- Symmetry. -/
theorem indep_symm {X Y Z : Varₜ} : Iₜ X Y Z → Iₜ Y X Z :=
  CondIndep.symm

/-- Decomposition: a function of an independent variable is independent. -/
theorem indep_mono_right {X Y Y' Z : Varₜ} : Y' ≤ Y → Iₜ X Y Z → Iₜ X Y' Z :=
  fun h hY => condIndep_of_condIndep_of_le_right hY h

variable {X X' Y Y' W Z : Set.Iic mΩ}

/-! ## Derived: symmetry and decomposition -/

theorem indep_comm : Iₜ X Y Z ↔ Iₜ Y X Z :=
  ⟨indep_symm, indep_symm⟩

/-- Decomposition on the left. -/
theorem indep_mono_left (h : X' ≤ X) : Iₜ X Y Z → Iₜ X' Y Z :=
  fun hX => indep_symm (indep_mono_right h (indep_symm hX))

theorem indep_mono (hX : X' ≤ X) (hY : Y' ≤ Y) : Iₜ X Y Z → Iₜ X' Y' Z :=
  fun h => indep_mono_left hX (indep_mono_right hY h)

/-- Decomposition, in the form of sets of variables. -/
theorem indep_of_indep_sup_left : Iₜ X (Y ⊔ W) Z → Iₜ X Y Z :=
  indep_mono_right le_sup_left

theorem indep_of_indep_sup_right : Iₜ X (Y ⊔ W) Z → Iₜ X W Z :=
  indep_mono_right le_sup_right

/-- The variables independent of `X` given `Z` form a lower set. -/
theorem isLowerSet_setOf_indep (X Z : Varₜ) : IsLowerSet {Y | Iₜ X Y Z} :=
  fun _ _ h hY => indep_mono_right h hY

/-! ## Axioms: triviality -/

/-- A variable determined by the conditioning one is independent of every variable. -/
theorem indep_of_le_cond_left {X Y Z : Varₜ} : X ≤ Z → Iₜ X Y Z := fun h => by
  have hXY := condIndepFun_of_measurable_left (m' := Z.val) (hm' := Z.property) (μ := μ)
    (mβ := X.val) (mβ' := Y.val) (X := id) (Y := id)
    (measurable_id'' (show (X : MeasurableSpace Ω) ≤ Z from h)) (measurable_id'' Y.property)
  rwa [condIndepFun_iff_condIndep, MeasurableSpace.comap_id, MeasurableSpace.comap_id] at hXY

/-! ## Derived: triviality -/

theorem indep_of_le_cond_right (h : Y ≤ Z) : Iₜ X Y Z :=
  indep_symm (indep_of_le_cond_left h)

/-- Every variable is independent of the conditioning one. -/
theorem indep_cond_self : Iₜ X Z Z :=
  indep_of_le_cond_right le_rfl

end StructureTemplate.Examples.CondIndepGraphoid
