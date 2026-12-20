import Mathlib.Order.Lattice
import Mathlib.Order.UpperLower.Basic

/-!
# API template: semi-graphoids and graphoids (conditional independence)

A ternary relation `Iₜ X Y Z` (`X` is independent of `Y` given `Z`) on a join-semilattice of
variables: σ-algebras ordered by inclusion, where `X ⊔ Y` is the joint variable and `Y' ≤ Y` says
that `Y'` is a function of `Y`; or sets of variables ordered by inclusion, with the union. The
semi-graphoid axioms come in two blocks, symmetry and decomposition, then weak union and
contraction, and give the chain rule `Iₜ X (Y ⊔ W) Z ↔ Iₜ X Y Z ∧ Iₜ X W (Z ⊔ Y)`. Two optional
blocks: triviality (a variable determined by the conditioning one is independent of everything) and
intersection (the graphoid axiom, which conditional independence satisfies only under extra
hypotheses: a positive law, disjoint sets of variables).

**The checklist is necessary, never sufficient.** Probabilistic conditional independence has no
finite complete axiomatization (Studený, *Conditional independence relations have no finite
complete characterization*, 1992): no finite list of rules of this shape characterizes the
relations that come from a probability law. A family that satisfies every axiom here may still
lack properties that conditional independence has, and the derived part holds for every
semi-graphoid, not only for probability.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and relation. For the conditional
   independence of sub-σ-algebras: `variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
   [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]`, then
   `local notation "Varₜ" => Set.Iic mΩ`,
   `local notation "Iₜ " X:max Y:max Z:max => CondIndep (Subtype.val (Z : Varₜ))
     (Subtype.val (X : Varₜ)) (Subtype.val (Y : Varₜ)) (Subtype.property (Z : Varₜ)) μ` (the
   ascriptions give the bound variable of `{Y | Iₜ X Y Z}` its type). Declare the variables before
   the notations that name them: a local notation can name a section variable declared above it,
   not one declared below it. In a later `variable` line, write such a type out
   (`variable {X Y Z : Set.Iic mΩ}`, not `Varₜ`): a `variable` command elaborates a local notation
   that names section variables to `sorry`, silently.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its relation (`indep_symm` is `CondIndep.symm`). Drop the blocks that do
   not apply.
4. **Rename** to the family's conventions (`CondIndep.symm`, `CondIndep.mono_right`,
   `condIndep_union_iff`). The derived proofs use only the axioms, so they compile with few
   changes.
5. **Check** with `#lint`.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** The variables live in `Type` here; use the family's universe.
* **Hypotheses.** Add the hypotheses the family needs, to the signature (a measure and its
  instances, a law on a product of finite types) or to single statements: the variables may have
  to be sub-σ-algebras of the ambient one (take `Set.Iic mΩ` as the variables, as above), and
  intersection needs a positive law and disjoint sets of variables (`Disjoint Y W`).
* **Variables that are functions.** For random variables (`CondIndepFun`), the joint variable is
  the pairing `fun ω => (f ω, g ω)`, and `f ≤ g` is "`f` factors through `g`": go through the
  σ-algebras they generate (`MeasurableSpace.comap`), where the template applies as it is.
* **Sets of variables.** With finite sets of coordinates, `⊔` is `∪` and `≤` is `⊆`; a family may
  state the axioms with `∪` on the other side (`S ∪ B` for `Z ⊔ Y`): rewrite with `sup_comm` in the
  proof of the axiom.
* **What is not here.** Composition (`Iₜ X Y Z → Iₜ X W Z → Iₜ X (Y ⊔ W) Z`) holds for graph
  separation and Gaussian laws but fails for probability (the parity of two fair bits); add it as a
  block for a compositional graphoid.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form, and rewrite proofs that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.

## Mathlib cases

`ProbabilityTheory.CondIndep` on sub-σ-algebras (symmetry and decomposition, triviality;
`Examples/CondIndepGraphoid.lean`): Mathlib states symmetry (`CondIndep.symm`), decomposition
(`condIndep_of_condIndep_of_le_right`) and triviality for functions
(`condIndepFun_of_measurable_left`) and for `⊥` (`condIndep_bot_left`), but not weak union nor
contraction. Outside Mathlib: `TauCeti.GraphicalModel.CondIndep` for laws on finite products, with
the chain rule (`condIndep_union_iff`) and intersection for positive laws
(`condIndep_union_iff_of_pos`). No Mathlib class bundles a semi-graphoid.
-/

namespace StructureTemplate.Graphoid

/-! ## Signature -/

/-- The variables (sub-σ-algebras, sets of coordinates). -/
axiom TVar : Type
/-- The variables form a join-semilattice: `X ⊔ Y` is the joint variable, and `Y' ≤ Y` says that
`Y'` is a function of `Y`. -/
axiom instSemilatticeSup : SemilatticeSup TVar

noncomputable instance : SemilatticeSup TVar := instSemilatticeSup

/-- `X` is independent of `Y` given `Z`. -/
axiom tindep : TVar → TVar → TVar → Prop

local notation "Varₜ" => TVar
local notation "Iₜ" => tindep

/-! ## Axioms: symmetry and decomposition -/

/-- Symmetry. -/
axiom indep_symm {X Y Z : Varₜ} : Iₜ X Y Z → Iₜ Y X Z

/-- Decomposition: a function of an independent variable is independent. -/
axiom indep_mono_right {X Y Y' Z : Varₜ} : Y' ≤ Y → Iₜ X Y Z → Iₜ X Y' Z

variable {X X' Y Y' W Z : Varₜ}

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
axiom indep_of_le_cond_left {X Y Z : Varₜ} : X ≤ Z → Iₜ X Y Z

/-! ## Derived: triviality -/

theorem indep_of_le_cond_right (h : Y ≤ Z) : Iₜ X Y Z :=
  indep_symm (indep_of_le_cond_left h)

/-- Every variable is independent of the conditioning one. -/
theorem indep_cond_self : Iₜ X Z Z :=
  indep_of_le_cond_right le_rfl

/-! ## Axioms: weak union and contraction -/

/-- Weak union: part of an independent variable can move into the conditioning. -/
axiom indep_weak_union {X Y W Z : Varₜ} : Iₜ X (Y ⊔ W) Z → Iₜ X Y (Z ⊔ W)

/-- Contraction. -/
axiom indep_contraction {X Y W Z : Varₜ} : Iₜ X Y Z → Iₜ X W (Z ⊔ Y) → Iₜ X (Y ⊔ W) Z

/-! ## Derived: weak union and contraction -/

/-- Weak union, for the other part. -/
theorem indep_weak_union' : Iₜ X (Y ⊔ W) Z → Iₜ X W (Z ⊔ Y) :=
  fun h => indep_weak_union (sup_comm Y W ▸ h)

/-- Weak union for a function of the independent variable. -/
theorem indep_weak_union_of_le (h : W ≤ Y) : Iₜ X Y Z → Iₜ X Y (Z ⊔ W) :=
  fun hY => indep_weak_union ((sup_eq_left.mpr h).symm ▸ hY)

/-- The chain rule: decomposition and weak union one way, contraction the other. -/
theorem indep_sup_right_iff : Iₜ X (Y ⊔ W) Z ↔ Iₜ X Y Z ∧ Iₜ X W (Z ⊔ Y) :=
  ⟨fun h => ⟨indep_of_indep_sup_left h, indep_weak_union' h⟩,
    fun h => indep_contraction h.1 h.2⟩

/-- The chain rule on the left. -/
theorem indep_sup_left_iff : Iₜ (X ⊔ W) Y Z ↔ Iₜ X Y Z ∧ Iₜ W Y (Z ⊔ X) := by
  rw [indep_comm, indep_sup_right_iff, indep_comm (X := Y), indep_comm (X := Y)]

/-- Both parts of an independent variable can move into the conditioning. -/
theorem indep_weak_union_both : Iₜ X (Y ⊔ W) Z → Iₜ X Y (Z ⊔ W) ∧ Iₜ X W (Z ⊔ Y) :=
  fun h => ⟨indep_weak_union h, indep_weak_union' h⟩

/-! ## Derived: weak union and contraction, with triviality -/

/-- The conditioning variable can join an independent one. -/
theorem indep_sup_cond_right_iff : Iₜ X (Y ⊔ Z) Z ↔ Iₜ X Y Z :=
  ⟨indep_of_indep_sup_left, fun h => indep_contraction h (indep_of_le_cond_right le_sup_left)⟩

theorem indep_sup_cond_left_iff : Iₜ (X ⊔ Z) Y Z ↔ Iₜ X Y Z := by
  rw [indep_comm, indep_sup_cond_right_iff, indep_comm]

/-! ## Axioms: intersection -/

/-- Intersection, the graphoid axiom. Conditional independence satisfies it for a positive law and
disjoint sets of variables, not in general (`Y = W` gives `Iₜ X Y (Z ⊔ Y)` for free). -/
axiom indep_intersection {X Y W Z : Varₜ} : Iₜ X Y (Z ⊔ W) → Iₜ X W (Z ⊔ Y) → Iₜ X (Y ⊔ W) Z

/-! ## Derived: intersection -/

theorem indep_of_intersection : Iₜ X Y (Z ⊔ W) → Iₜ X W (Z ⊔ Y) → Iₜ X Y Z :=
  fun h h' => indep_of_indep_sup_left (indep_intersection h h')

/-- The chain rule of a graphoid: weak union one way, intersection the other. -/
theorem indep_sup_right_iff_of_intersection :
    Iₜ X (Y ⊔ W) Z ↔ Iₜ X Y (Z ⊔ W) ∧ Iₜ X W (Z ⊔ Y) :=
  ⟨indep_weak_union_both, fun h => indep_intersection h.1 h.2⟩

end StructureTemplate.Graphoid
