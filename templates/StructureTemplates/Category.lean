import Mathlib.CategoryTheory.Category.Basic

/-!
# API template: category, groupoid, duality

A family of morphisms with a composition and identities: the laws of a category and the API they
give (cancellation, monomorphisms, epimorphisms, isomorphisms, the `Category` structure), with two
optional blocks: groupoid (every morphism has an inverse) and duality (an involution reversing
composition, like the dual of an isogeny).

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For isogenies:
   `local notation "Homₜ" => TauCeti.Isogeny`, `local infixr:80 " ⊚ " => TauCeti.Isogeny.comp`,
   `local notation "𝟙ₜ" => TauCeti.Isogeny.id`, `local notation "dualₜ" => TauCeti.Isogeny.dual`.
   A composition in diagrammatic order fits too: `local notation:80 g:81 " ⊚ " f:80 => f.trans g`.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. Drop the blocks that do not apply.
4. **Rename** to the family's conventions (`trans_assoc` for `comp_assoc` when composition is
   `trans`, `symm_symm` for `inv_inv`, …). Every other declaration then compiles unchanged: its
   proof uses only the axioms.

The `simp` attributes are those the family's declarations should carry.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects and morphisms live in `Type` here; use the family's universes (`Type u`,
  `Sort u`, several of them).
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object,
  such as `[W.IsElliptic]`, a context of variables) or to single statements (a condition on the
  morphisms, a nonzero degree).
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong in the
  template too.
-/

namespace StructureTemplate.Category

/-! ## Signature -/

/-- The objects. -/
axiom TObj : Type
/-- The morphisms from `X` to `Y`. -/
axiom THom : TObj → TObj → Type
/-- Composition: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `X`. -/
axiom tid (X : TObj) : THom X X

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid

/-! ## Axioms: category -/

/-- Composition is associative. -/
axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

/-- The identity is a unit on the left. -/
@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

/-- The identity is a unit on the right. -/
@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

variable {V W X Y Z : Objₜ}

/-! ## Derived: category -/

theorem whisker_eq (h : Homₜ Y Z) {f g : Homₜ X Y} (w : f = g) : h ⊚ f = h ⊚ g := by rw [w]

theorem eq_whisker {f g : Homₜ Y Z} (w : f = g) (h : Homₜ X Y) : f ⊚ h = g ⊚ h := by rw [w]

theorem comp_ite {P : Prop} [Decidable P] (h : Homₜ Y Z) (f g : Homₜ X Y) :
    h ⊚ (if P then f else g) = if P then h ⊚ f else h ⊚ g := by
  split_ifs <;> rfl

theorem ite_comp {P : Prop} [Decidable P] (f g : Homₜ Y Z) (h : Homₜ X Y) :
    (if P then f else g) ⊚ h = if P then f ⊚ h else g ⊚ h := by
  split_ifs <;> rfl

/-- A morphism that every morphism absorbs on the right is the identity. -/
theorem id_of_comp_left_id (e : Homₜ X X) (w : ∀ {Y : Objₜ} (g : Homₜ X Y), g ⊚ e = g) :
    e = 𝟙ₜ X := by
  rw [← id_comp e, w]

/-- A morphism that every morphism absorbs on the left is the identity. -/
theorem id_of_comp_right_id (e : Homₜ X X) (w : ∀ {Y : Objₜ} (g : Homₜ Y X), e ⊚ g = g) :
    e = 𝟙ₜ X := by
  rw [← comp_id e, w]

/-- `f` is a monomorphism: it cancels on the left. -/
def Mono (f : Homₜ X Y) : Prop :=
  ∀ ⦃W : Objₜ⦄ (g h : Homₜ W X), f ⊚ g = f ⊚ h → g = h

/-- `f` is an epimorphism: it cancels on the right. -/
def Epi (f : Homₜ X Y) : Prop :=
  ∀ ⦃Z : Objₜ⦄ (g h : Homₜ Y Z), g ⊚ f = h ⊚ f → g = h

theorem Mono.cancel {f : Homₜ X Y} (hf : Mono f) {g h : Homₜ W X} : f ⊚ g = f ⊚ h ↔ g = h :=
  ⟨hf g h, fun e => by rw [e]⟩

theorem Epi.cancel {f : Homₜ X Y} (hf : Epi f) {g h : Homₜ Y Z} : g ⊚ f = h ⊚ f ↔ g = h :=
  ⟨hf g h, fun e => by rw [e]⟩

theorem mono_id (X : Objₜ) : Mono (𝟙ₜ X) := fun _ g h e => by
  simpa only [id_comp] using e

theorem epi_id (X : Objₜ) : Epi (𝟙ₜ X) := fun _ g h e => by
  simpa only [comp_id] using e

theorem mono_comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : Mono f) (hg : Mono g) : Mono (g ⊚ f) := by
  intro W a b e
  apply hf a b
  apply hg
  simpa only [comp_assoc] using e

theorem epi_comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : Epi f) (hg : Epi g) : Epi (g ⊚ f) := by
  intro W a b e
  apply hg a b
  apply hf
  simpa only [comp_assoc] using e

theorem mono_of_mono_comp {f : Homₜ X Y} {g : Homₜ Y Z} (h : Mono (g ⊚ f)) : Mono f := by
  intro W a b e
  apply h a b
  simp only [comp_assoc, e]

theorem epi_of_epi_comp {f : Homₜ X Y} {g : Homₜ Y Z} (h : Epi (g ⊚ f)) : Epi g := by
  intro W a b e
  apply h a b
  simp only [← comp_assoc, e]

/-- `f` has a two-sided inverse. -/
def IsIso (f : Homₜ X Y) : Prop :=
  ∃ g : Homₜ Y X, g ⊚ f = 𝟙ₜ X ∧ f ⊚ g = 𝟙ₜ Y

theorem isIso_id (X : Objₜ) : IsIso (𝟙ₜ X) :=
  ⟨𝟙ₜ X, id_comp _, comp_id _⟩

/-- A left inverse and a right inverse of the same morphism are equal. -/
theorem left_inv_eq_right_inv {f : Homₜ X Y} {g g' : Homₜ Y X} (hg : g ⊚ f = 𝟙ₜ X)
    (hg' : f ⊚ g' = 𝟙ₜ Y) : g = g' := by
  rw [← comp_id g, ← hg', ← comp_assoc, hg, id_comp]

theorem IsIso.comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : IsIso f) (hg : IsIso g) :
    IsIso (g ⊚ f) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨f' ⊚ g', ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc g' g f, hg₁, id_comp, hf₁]
  · rw [comp_assoc, ← comp_assoc f f' g', hf₂, id_comp, hg₂]

theorem IsIso.mono {f : Homₜ X Y} (hf : IsIso f) : Mono f := by
  obtain ⟨g, hg, -⟩ := hf
  intro W a b e
  rw [← id_comp a, ← id_comp b, ← hg, comp_assoc, comp_assoc, e]

theorem IsIso.epi {f : Homₜ X Y} (hf : IsIso f) : Epi f := by
  obtain ⟨g, -, hg⟩ := hf
  intro Z a b e
  rw [← comp_id a, ← comp_id b, ← hg, ← comp_assoc, ← comp_assoc, e]

/-- The category whose morphisms are the family's (`f ≫ g` is `g ⊚ f`). A definition, not an
instance: the objects may carry other categories. (`noncomputable` because the template's operations
are axioms; a family whose operations compute drops it.) -/
@[instance_reducible] noncomputable def toCategory : CategoryTheory.Category Objₜ where
  Hom := Homₜ
  id := 𝟙ₜ
  comp f g := g ⊚ f
  id_comp f := comp_id f
  comp_id f := id_comp f
  assoc f g h := (comp_assoc h g f).symm

/-! ## Signature: groupoid -/

/-- The inverse. -/
axiom tinv {X Y : Objₜ} : Homₜ X Y → Homₜ Y X

local postfix:max "⁻¹ₜ" => tinv

/-! ## Axioms: groupoid -/

@[simp] axiom inv_comp_self {X Y : Objₜ} (f : Homₜ X Y) : f⁻¹ₜ ⊚ f = 𝟙ₜ X

@[simp] axiom comp_inv_self {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ f⁻¹ₜ = 𝟙ₜ Y

/-! ## Derived: groupoid -/

/-- A left inverse is the inverse. -/
theorem inv_eq_of_comp_eq_id {f : Homₜ X Y} {g : Homₜ Y X} (h : g ⊚ f = 𝟙ₜ X) : f⁻¹ₜ = g :=
  (left_inv_eq_right_inv h (comp_inv_self f)).symm

/-- A right inverse is the inverse. -/
theorem inv_eq_of_comp_eq_id' {f : Homₜ X Y} {g : Homₜ Y X} (h : f ⊚ g = 𝟙ₜ Y) : f⁻¹ₜ = g :=
  left_inv_eq_right_inv (inv_comp_self f) h

@[simp] theorem inv_inv (f : Homₜ X Y) : f⁻¹ₜ⁻¹ₜ = f :=
  inv_eq_of_comp_eq_id (comp_inv_self f)

@[simp] theorem inv_id (X : Objₜ) : (𝟙ₜ X)⁻¹ₜ = 𝟙ₜ X :=
  inv_eq_of_comp_eq_id (id_comp _)

@[simp] theorem inv_comp (g : Homₜ Y Z) (f : Homₜ X Y) : (g ⊚ f)⁻¹ₜ = f⁻¹ₜ ⊚ g⁻¹ₜ :=
  inv_eq_of_comp_eq_id <| by
    rw [comp_assoc, ← comp_assoc g⁻¹ₜ g f, inv_comp_self, id_comp, inv_comp_self]

@[simp] theorem inv_comp_cancel_left (f : Homₜ X Y) (g : Homₜ W X) : f⁻¹ₜ ⊚ f ⊚ g = g := by
  rw [← comp_assoc, inv_comp_self, id_comp]

@[simp] theorem comp_inv_cancel_left (f : Homₜ X Y) (g : Homₜ W Y) : f ⊚ f⁻¹ₜ ⊚ g = g := by
  rw [← comp_assoc, comp_inv_self, id_comp]

theorem comp_inv_cancel_right (g : Homₜ Y Z) (f : Homₜ X Y) : (g ⊚ f) ⊚ f⁻¹ₜ = g := by
  rw [comp_assoc, comp_inv_self, comp_id]

theorem inv_comp_cancel_right (g : Homₜ X Z) (f : Homₜ X Y) : (g ⊚ f⁻¹ₜ) ⊚ f = g := by
  rw [comp_assoc, inv_comp_self, comp_id]

theorem cancel_left {f : Homₜ Y Z} {g h : Homₜ X Y} : f ⊚ g = f ⊚ h ↔ g = h :=
  ⟨fun e => by rw [← inv_comp_cancel_left f g, e, inv_comp_cancel_left], fun e => by rw [e]⟩

theorem cancel_right {f : Homₜ X Y} {g h : Homₜ Y Z} : g ⊚ f = h ⊚ f ↔ g = h :=
  ⟨fun e => by rw [← comp_inv_cancel_right g f, e, comp_inv_cancel_right], fun e => by rw [e]⟩

theorem inv_injective : Function.Injective (fun f : Homₜ X Y => f⁻¹ₜ) := fun f g e => by
  simpa only [inv_inv] using congrArg (fun k => k⁻¹ₜ) e

@[simp] theorem inv_inj {f g : Homₜ X Y} : f⁻¹ₜ = g⁻¹ₜ ↔ f = g :=
  inv_injective.eq_iff

theorem eq_inv_comp_iff {f : Homₜ X Y} {g : Homₜ W X} {h : Homₜ W Y} :
    g = f⁻¹ₜ ⊚ h ↔ f ⊚ g = h := by
  constructor
  · rintro rfl
    exact comp_inv_cancel_left f h
  · rintro rfl
    exact (inv_comp_cancel_left f g).symm

theorem comp_inv_eq_iff {f : Homₜ X Y} {g : Homₜ Y Z} {h : Homₜ X Z} :
    g = h ⊚ f⁻¹ₜ ↔ g ⊚ f = h := by
  constructor
  · rintro rfl
    exact inv_comp_cancel_right h f
  · rintro rfl
    exact (comp_inv_cancel_right g f).symm

theorem isIso (f : Homₜ X Y) : IsIso f :=
  ⟨f⁻¹ₜ, inv_comp_self f, comp_inv_self f⟩

/-! ## Signature: duality -/

/-- The dual: an involution that reverses composition. -/
axiom tdual {X Y : Objₜ} : Homₜ X Y → Homₜ Y X

local notation "dualₜ" => tdual

/-! ## Axioms: duality -/

@[simp] axiom dual_dual {X Y : Objₜ} (f : Homₜ X Y) : dualₜ (dualₜ f) = f

@[simp] axiom dual_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) :
    dualₜ (g ⊚ f) = dualₜ f ⊚ dualₜ g

/-! ## Derived: duality -/

@[simp] theorem dual_id (X : Objₜ) : dualₜ (𝟙ₜ X) = 𝟙ₜ X := by
  have h := dual_comp (𝟙ₜ X) (dualₜ (𝟙ₜ X))
  rw [id_comp, dual_dual, id_comp] at h
  exact h.symm

theorem dual_injective : Function.Injective (fun f : Homₜ X Y => dualₜ f) := fun f g e => by
  simpa only [dual_dual] using congrArg (fun k => dualₜ k) e

@[simp] theorem dual_inj {f g : Homₜ X Y} : dualₜ f = dualₜ g ↔ f = g :=
  dual_injective.eq_iff

theorem dual_eq_iff {f : Homₜ X Y} {g : Homₜ Y X} : dualₜ f = g ↔ f = dualₜ g := by
  constructor <;> rintro rfl <;> simp only [dual_dual]

theorem IsIso.dual {f : Homₜ X Y} (hf : IsIso f) : IsIso (dualₜ f) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  exact ⟨dualₜ g, by rw [← dual_comp, h₂, dual_id], by rw [← dual_comp, h₁, dual_id]⟩

theorem Mono.dual {f : Homₜ X Y} (hf : Mono f) : Epi (dualₜ f) := by
  intro Z a b e
  have e' := congrArg (fun k => dualₜ k) e
  simp only [dual_comp, dual_dual] at e'
  exact dual_injective (hf _ _ e')

theorem Epi.dual {f : Homₜ X Y} (hf : Epi f) : Mono (dualₜ f) := by
  intro W a b e
  have e' := congrArg (fun k => dualₜ k) e
  simp only [dual_comp, dual_dual] at e'
  exact dual_injective (hf _ _ e')

end StructureTemplate.Category
