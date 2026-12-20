import Mathlib.CategoryTheory.Groupoid
import Mathlib.Logic.Equiv.Defs

/-!
# Example: the category template instantiated for `Equiv`

Generated from `StructureTemplates/Category.lean`: the signature points at `Equiv`, the axioms are
Mathlib's lemmas, the duality and preadditive blocks are dropped, and every other line is the
template's, unchanged.
-/

namespace StructureTemplate.Examples.EquivGroupoid

open CategoryTheory

/-! ## Signature -/

local notation "Objₜ" => Type
local notation "Homₜ" => Equiv
local notation:80 g:81 " ⊚ " f:80 => Equiv.trans f g
local notation "𝟙ₜ" => Equiv.refl
local postfix:max "⁻¹ₜ" => Equiv.symm

/-! ## Axioms: category -/

theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  (Equiv.trans_assoc f g h).symm

@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  Equiv.trans_refl f

@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  Equiv.refl_trans f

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
  rw [← id_comp (f := e), w]

/-- A morphism that every morphism absorbs on the left is the identity. -/
theorem id_of_comp_right_id (e : Homₜ X X) (w : ∀ {Y : Objₜ} (g : Homₜ Y X), e ⊚ g = g) :
    e = 𝟙ₜ X := by
  rw [← comp_id (f := e), w]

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
  ⟨𝟙ₜ X, id_comp .., comp_id ..⟩

/-- A left inverse and a right inverse of the same morphism are equal. -/
theorem left_inv_eq_right_inv {f : Homₜ X Y} {g g' : Homₜ Y X} (hg : g ⊚ f = 𝟙ₜ X)
    (hg' : f ⊚ g' = 𝟙ₜ Y) : g = g' := by
  rw [← comp_id (f := g), ← hg', ← comp_assoc, hg, id_comp]

theorem IsIso.comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : IsIso f) (hg : IsIso g) :
    IsIso (g ⊚ f) := by
  obtain ⟨f', hf₁, hf₂⟩ := hf
  obtain ⟨g', hg₁, hg₂⟩ := hg
  refine ⟨f' ⊚ g', ?_, ?_⟩
  · rw [comp_assoc, ← comp_assoc (h := g') (g := g) (f := f), hg₁, id_comp, hf₁]
  · rw [comp_assoc, ← comp_assoc (h := f) (g := f') (f := g'), hf₂, id_comp, hg₂]

theorem IsIso.mono {f : Homₜ X Y} (hf : IsIso f) : Mono f := by
  obtain ⟨g, hg, -⟩ := hf
  intro W a b e
  rw [← id_comp (f := a), ← id_comp (f := b), ← hg, comp_assoc, comp_assoc, e]

theorem IsIso.epi {f : Homₜ X Y} (hf : IsIso f) : Epi f := by
  obtain ⟨g, -, hg⟩ := hf
  intro Z a b e
  rw [← comp_id (f := a), ← comp_id (f := b), ← hg, ← comp_assoc, ← comp_assoc, e]

/-- The category whose morphisms are the family's (`f ≫ g` is `g ⊚ f`). A definition, not an
instance: the objects may carry other categories. (`noncomputable` because the template's operations
are axioms; a family whose operations compute drops it.) -/
@[instance_reducible] noncomputable def toCategory : Category Objₜ where
  Hom := Homₜ
  id := 𝟙ₜ
  comp f g := g ⊚ f
  id_comp f := comp_id (f := f)
  comp_id f := id_comp (f := f)
  assoc f g h := (comp_assoc (h := h) (g := g) (f := f)).symm

/-! ## Axioms: groupoid -/

@[simp] theorem inv_comp_self {X Y : Objₜ} (f : Homₜ X Y) : f⁻¹ₜ ⊚ f = 𝟙ₜ X :=
  Equiv.self_trans_symm f

@[simp] theorem comp_inv_self {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ f⁻¹ₜ = 𝟙ₜ Y :=
  Equiv.symm_trans_self f

/-! ## Derived: groupoid -/

/-- A left inverse is the inverse. -/
theorem inv_eq_of_comp_eq_id {f : Homₜ X Y} {g : Homₜ Y X} (h : g ⊚ f = 𝟙ₜ X) : f⁻¹ₜ = g :=
  (left_inv_eq_right_inv h (comp_inv_self (f := f))).symm

/-- A right inverse is the inverse. -/
theorem inv_eq_of_comp_eq_id' {f : Homₜ X Y} {g : Homₜ Y X} (h : f ⊚ g = 𝟙ₜ Y) : f⁻¹ₜ = g :=
  left_inv_eq_right_inv (inv_comp_self (f := f)) h

@[simp] theorem inv_inv (f : Homₜ X Y) : f⁻¹ₜ⁻¹ₜ = f :=
  inv_eq_of_comp_eq_id (comp_inv_self (f := f))

@[simp] theorem inv_id (X : Objₜ) : (𝟙ₜ X)⁻¹ₜ = 𝟙ₜ X :=
  inv_eq_of_comp_eq_id (id_comp ..)

@[simp] theorem inv_comp (g : Homₜ Y Z) (f : Homₜ X Y) : (g ⊚ f)⁻¹ₜ = f⁻¹ₜ ⊚ g⁻¹ₜ :=
  inv_eq_of_comp_eq_id <| by
    rw [comp_assoc, ← comp_assoc (h := g⁻¹ₜ) (g := g) (f := f), inv_comp_self, id_comp,
      inv_comp_self]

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
  ⟨f⁻¹ₜ, inv_comp_self (f := f), comp_inv_self (f := f)⟩

/-- The groupoid whose morphisms are the family's, on the category `toCategory`. A definition, not
an instance, like `toCategory`. -/
@[instance_reducible] noncomputable def toGroupoid : Groupoid Objₜ :=
  { toCategory with
    inv := fun f => f⁻¹ₜ
    inv_comp := fun f => comp_inv_self (f := f)
    comp_inv := fun f => inv_comp_self (f := f) }

end StructureTemplate.Examples.EquivGroupoid
