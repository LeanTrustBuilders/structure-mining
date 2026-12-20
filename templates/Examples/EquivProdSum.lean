import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Example: the monoidal template instantiated for `Equiv`, with `Prod` and `Sum`

Generated from `StructureTemplates/Monoidal.lean`: the signature points at equivalences of types,
with the product as tensor product (`Equiv.prodCongr`, `prodAssoc`, `punitProd`, `prodPUnit`,
`prodComm`) and the sum as second tensor product with `Equiv.prodSumDistrib` as distributor; the
axioms are theorems about Mathlib's definitions, proved by evaluating on elements; every other line
is the template's, unchanged. The inverses are notations with arguments (`α⁻¹ₜ X Y Z` is
`(Equiv.prodAssoc X Y Z).symm`), and the unitors fix the universe of `PUnit` to that of `Unit`.
-/

namespace StructureTemplate.Examples.EquivProdSum

open CategoryTheory

/-! ## Signature -/

local notation "Objₜ" => Type
local notation "Homₜ" => Equiv
local notation:80 g:81 " ⊚ " f:80 => Equiv.trans f g
local notation "𝟙ₜ" => Equiv.refl
local infixr:70 " ⊗ₒₜ " => Prod
local infixr:70 " ⊗ₘₜ " => Equiv.prodCongr
local notation "𝟙_ₜ" => Unit
local notation "αₜ" => Equiv.prodAssoc
local notation "α⁻¹ₜ " X:max Y:max Z:max => Equiv.symm (Equiv.prodAssoc X Y Z)
local notation "λₜ " X:max => (Equiv.punitProd X : Unit × X ≃ X)
local notation "λ⁻¹ₜ " X:max => Equiv.symm (Equiv.punitProd X : Unit × X ≃ X)
local notation "ρₜ " X:max => (Equiv.prodPUnit X : X × Unit ≃ X)
local notation "ρ⁻¹ₜ " X:max => Equiv.symm (Equiv.prodPUnit X : X × Unit ≃ X)

/-! ## Axioms: category -/

theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  (Equiv.trans_assoc f g h).symm

@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  Equiv.trans_refl f

@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  Equiv.refl_trans f

/-! ## Axioms: monoidal -/

/-- The tensor product of two identities is an identity. -/
@[simp] theorem id_tensorHom_id (X Y : Objₜ) : 𝟙ₜ X ⊗ₘₜ 𝟙ₜ Y = 𝟙ₜ (X ⊗ₒₜ Y) :=
  Equiv.prodCongr_refl_refl

/-- The tensor product of morphisms commutes with composition (interchange law). -/
@[simp] theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Objₜ} (g₁ : Homₜ Y₁ Z₁)
    (g₂ : Homₜ Y₂ Z₂) (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) :
    (g₁ ⊗ₘₜ g₂) ⊚ (f₁ ⊗ₘₜ f₂) = (g₁ ⊚ f₁) ⊗ₘₜ (g₂ ⊚ f₂) :=
  Equiv.prodCongr_trans_prodCongr f₁ f₂ g₁ g₂

@[simp] theorem associatorInv_comp_associator (X Y Z : Objₜ) :
    α⁻¹ₜ X Y Z ⊚ αₜ X Y Z = 𝟙ₜ ((X ⊗ₒₜ Y) ⊗ₒₜ Z) :=
  Equiv.self_trans_symm _

@[simp] theorem associator_comp_associatorInv (X Y Z : Objₜ) :
    αₜ X Y Z ⊚ α⁻¹ₜ X Y Z = 𝟙ₜ (X ⊗ₒₜ Y ⊗ₒₜ Z) :=
  Equiv.symm_trans_self _

@[simp] theorem leftUnitorInv_comp_leftUnitor (X : Objₜ) : λ⁻¹ₜ X ⊚ λₜ X = 𝟙ₜ (𝟙_ₜ ⊗ₒₜ X) :=
  Equiv.self_trans_symm _

@[simp] theorem leftUnitor_comp_leftUnitorInv (X : Objₜ) : λₜ X ⊚ λ⁻¹ₜ X = 𝟙ₜ X :=
  Equiv.symm_trans_self _

@[simp] theorem rightUnitorInv_comp_rightUnitor (X : Objₜ) : ρ⁻¹ₜ X ⊚ ρₜ X = 𝟙ₜ (X ⊗ₒₜ 𝟙_ₜ) :=
  Equiv.self_trans_symm _

@[simp] theorem rightUnitor_comp_rightUnitorInv (X : Objₜ) : ρₜ X ⊚ ρ⁻¹ₜ X = 𝟙ₜ X :=
  Equiv.symm_trans_self _

/-- The associator is natural. -/
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Objₜ} (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂)
    (f₃ : Homₜ X₃ Y₃) :
    αₜ Y₁ Y₂ Y₃ ⊚ ((f₁ ⊗ₘₜ f₂) ⊗ₘₜ f₃) = (f₁ ⊗ₘₜ f₂ ⊗ₘₜ f₃) ⊚ αₜ X₁ X₂ X₃ :=
  Equiv.ext fun ⟨⟨_, _⟩, _⟩ => rfl

/-- The left unitor is natural. -/
theorem leftUnitor_naturality {X Y : Objₜ} (f : Homₜ X Y) : λₜ Y ⊚ (𝟙ₜ 𝟙_ₜ ⊗ₘₜ f) = f ⊚ λₜ X :=
  Equiv.ext fun ⟨_, _⟩ => rfl

/-- The right unitor is natural. -/
theorem rightUnitor_naturality {X Y : Objₜ} (f : Homₜ X Y) : ρₜ Y ⊚ (f ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) = f ⊚ ρₜ X :=
  Equiv.ext fun ⟨_, _⟩ => rfl

/-- The pentagon: the two ways from `((W ⊗ X) ⊗ Y) ⊗ Z` to `W ⊗ (X ⊗ (Y ⊗ Z))` agree. -/
@[simp] theorem pentagon (W X Y Z : Objₜ) :
    (𝟙ₜ W ⊗ₘₜ αₜ X Y Z) ⊚ αₜ W (X ⊗ₒₜ Y) Z ⊚ (αₜ W X Y ⊗ₘₜ 𝟙ₜ Z) =
      αₜ W X (Y ⊗ₒₜ Z) ⊚ αₜ (W ⊗ₒₜ X) Y Z :=
  Equiv.ext fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl

/-- The triangle: the two ways from `(X ⊗ 𝟙_) ⊗ Y` to `X ⊗ Y` agree. -/
@[simp] theorem triangle (X Y : Objₜ) : (𝟙ₜ X ⊗ₘₜ λₜ Y) ⊚ αₜ X 𝟙_ₜ Y = ρₜ X ⊗ₘₜ 𝟙ₜ Y :=
  Equiv.ext fun ⟨⟨_, _⟩, _⟩ => rfl

variable {V W X Y Z X' Y' Z' X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ : Objₜ}

/-! ## Derived: category -/

/-- A left inverse and a right inverse of the same morphism are equal. -/
theorem left_inv_eq_right_inv {f : Homₜ X Y} {g g' : Homₜ Y X} (hg : g ⊚ f = 𝟙ₜ X)
    (hg' : f ⊚ g' = 𝟙ₜ Y) : g = g' := by
  rw [← comp_id (f := g), ← hg', ← comp_assoc, hg, id_comp]

/-- A morphism with a right inverse cancels on the right. -/
theorem cancel_right_of_comp_eq_id {a : Homₜ X Y} {a' : Homₜ Y X} (ha : a ⊚ a' = 𝟙ₜ Y)
    {f g : Homₜ Y Z} (e : f ⊚ a = g ⊚ a) : f = g := by
  rw [← comp_id (f := f), ← comp_id (f := g), ← ha, ← comp_assoc, ← comp_assoc, e]

/-- A morphism with a left inverse cancels on the left. -/
theorem cancel_left_of_comp_eq_id {b : Homₜ Y Z} {b' : Homₜ Z Y} (hb : b' ⊚ b = 𝟙ₜ Y)
    {f g : Homₜ X Y} (e : b ⊚ f = b ⊚ g) : f = g := by
  rw [← id_comp (f := f), ← id_comp (f := g), ← hb, comp_assoc, comp_assoc, e]

/-- A naturality square whose vertical sides are isomorphisms gives the square of the inverses. -/
theorem naturality_inv {f : Homₜ X Y} {g : Homₜ X' Y'} {a : Homₜ X X'} {a' : Homₜ X' X}
    {b : Homₜ Y Y'} {b' : Homₜ Y' Y} (ha : a ⊚ a' = 𝟙ₜ X') (hb : b' ⊚ b = 𝟙ₜ Y)
    (h : b ⊚ f = g ⊚ a) : b' ⊚ g = f ⊚ a' := by
  rw [← comp_id (f := g), ← ha, ← comp_assoc (h := g), ← h, comp_assoc, ← comp_assoc (h := b'),
    hb, id_comp]

/-- The category whose morphisms are the family's (`f ≫ g` is `g ⊚ f`). A definition, not an
instance: the objects may carry other categories. -/
@[instance_reducible] noncomputable def toCategory : Category Objₜ where
  Hom := Homₜ
  id := 𝟙ₜ
  comp f g := g ⊚ f
  id_comp f := comp_id (f := f)
  comp_id f := id_comp (f := f)
  assoc f g h := (comp_assoc (h := h) (g := g) (f := f)).symm

/-! ## Derived: monoidal -/

@[simp] theorem tensorHom_comp_tensorHom_assoc (g₁ : Homₜ Y₁ Z₁) (g₂ : Homₜ Y₂ Z₂)
    (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) (h : Homₜ W (X₁ ⊗ₒₜ X₂)) :
    (g₁ ⊗ₘₜ g₂) ⊚ (f₁ ⊗ₘₜ f₂) ⊚ h = ((g₁ ⊚ f₁) ⊗ₘₜ (g₂ ⊚ f₂)) ⊚ h := by
  rw [← comp_assoc, tensorHom_comp_tensorHom]

@[simp] theorem associatorInv_comp_associator_assoc (h : Homₜ W ((X ⊗ₒₜ Y) ⊗ₒₜ Z)) :
    α⁻¹ₜ X Y Z ⊚ αₜ X Y Z ⊚ h = h := by
  rw [← comp_assoc, associatorInv_comp_associator, id_comp]

@[simp] theorem associator_comp_associatorInv_assoc (h : Homₜ W (X ⊗ₒₜ Y ⊗ₒₜ Z)) :
    αₜ X Y Z ⊚ α⁻¹ₜ X Y Z ⊚ h = h := by
  rw [← comp_assoc, associator_comp_associatorInv, id_comp]

@[simp] theorem leftUnitorInv_comp_leftUnitor_assoc (h : Homₜ W (𝟙_ₜ ⊗ₒₜ X)) :
    λ⁻¹ₜ X ⊚ λₜ X ⊚ h = h := by
  rw [← comp_assoc, leftUnitorInv_comp_leftUnitor, id_comp]

@[simp] theorem leftUnitor_comp_leftUnitorInv_assoc (h : Homₜ W X) : λₜ X ⊚ λ⁻¹ₜ X ⊚ h = h := by
  rw [← comp_assoc, leftUnitor_comp_leftUnitorInv, id_comp]

@[simp] theorem rightUnitorInv_comp_rightUnitor_assoc (h : Homₜ W (X ⊗ₒₜ 𝟙_ₜ)) :
    ρ⁻¹ₜ X ⊚ ρₜ X ⊚ h = h := by
  rw [← comp_assoc, rightUnitorInv_comp_rightUnitor, id_comp]

@[simp] theorem rightUnitor_comp_rightUnitorInv_assoc (h : Homₜ W X) :
    ρₜ X ⊚ ρ⁻¹ₜ X ⊚ h = h := by
  rw [← comp_assoc, rightUnitor_comp_rightUnitorInv, id_comp]

theorem associator_naturality_assoc (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) (f₃ : Homₜ X₃ Y₃)
    (h : Homₜ W ((X₁ ⊗ₒₜ X₂) ⊗ₒₜ X₃)) :
    αₜ Y₁ Y₂ Y₃ ⊚ ((f₁ ⊗ₘₜ f₂) ⊗ₘₜ f₃) ⊚ h = (f₁ ⊗ₘₜ f₂ ⊗ₘₜ f₃) ⊚ αₜ X₁ X₂ X₃ ⊚ h := by
  rw [← comp_assoc, associator_naturality (f₁ := f₁) (f₂ := f₂) (f₃ := f₃), comp_assoc]

@[simp] theorem pentagon_assoc (W X Y Z : Objₜ) (h : Homₜ V (((W ⊗ₒₜ X) ⊗ₒₜ Y) ⊗ₒₜ Z)) :
    (𝟙ₜ W ⊗ₘₜ αₜ X Y Z) ⊚ αₜ W (X ⊗ₒₜ Y) Z ⊚ (αₜ W X Y ⊗ₘₜ 𝟙ₜ Z) ⊚ h =
      αₜ W X (Y ⊗ₒₜ Z) ⊚ αₜ (W ⊗ₒₜ X) Y Z ⊚ h := by
  rw [← comp_assoc (f := h), ← comp_assoc (f := h), pentagon (W := W) (X := X) (Y := Y) (Z := Z),
    comp_assoc]

@[simp] theorem triangle_assoc (X Y : Objₜ) (h : Homₜ W ((X ⊗ₒₜ 𝟙_ₜ) ⊗ₒₜ Y)) :
    (𝟙ₜ X ⊗ₘₜ λₜ Y) ⊚ αₜ X 𝟙_ₜ Y ⊚ h = (ρₜ X ⊗ₘₜ 𝟙ₜ Y) ⊚ h := by
  rw [← comp_assoc, triangle (X := X) (Y := Y)]

/-- The tensor product of two morphisms, one factor at a time (Mathlib's `tensorHom_def`). -/
theorem tensorHom_def (f : Homₜ X X') (g : Homₜ Y Y') :
    f ⊗ₘₜ g = (𝟙ₜ X' ⊗ₘₜ g) ⊚ (f ⊗ₘₜ 𝟙ₜ Y) := by
  rw [tensorHom_comp_tensorHom, id_comp, comp_id]

/-- The tensor product of two morphisms, one factor at a time, in the other order. -/
theorem tensorHom_def' (f : Homₜ X X') (g : Homₜ Y Y') :
    f ⊗ₘₜ g = (f ⊗ₘₜ 𝟙ₜ Y') ⊚ (𝟙ₜ X ⊗ₘₜ g) := by
  rw [tensorHom_comp_tensorHom, id_comp, comp_id]

/-- The two factors of a tensor product act independently (Mathlib's `whisker_exchange`). -/
theorem whisker_exchange (f : Homₜ X X') (g : Homₜ Y Y') :
    (𝟙ₜ X' ⊗ₘₜ g) ⊚ (f ⊗ₘₜ 𝟙ₜ Y) = (f ⊗ₘₜ 𝟙ₜ Y') ⊚ (𝟙ₜ X ⊗ₘₜ g) := by
  rw [← tensorHom_def, ← tensorHom_def']

/-- The tensor product of two isomorphisms is an isomorphism. -/
theorem tensorHom_comp_tensorHom_eq_id {f : Homₜ X X'} {f' : Homₜ X' X} {g : Homₜ Y Y'}
    {g' : Homₜ Y' Y} (hf : f' ⊚ f = 𝟙ₜ X) (hg : g' ⊚ g = 𝟙ₜ Y) :
    (f' ⊗ₘₜ g') ⊚ (f ⊗ₘₜ g) = 𝟙ₜ (X ⊗ₒₜ Y) := by
  rw [tensorHom_comp_tensorHom, hf, hg, id_tensorHom_id]

theorem associatorInv_naturality (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) (f₃ : Homₜ X₃ Y₃) :
    α⁻¹ₜ Y₁ Y₂ Y₃ ⊚ (f₁ ⊗ₘₜ f₂ ⊗ₘₜ f₃) = ((f₁ ⊗ₘₜ f₂) ⊗ₘₜ f₃) ⊚ α⁻¹ₜ X₁ X₂ X₃ :=
  naturality_inv (associator_comp_associatorInv ..) (associatorInv_comp_associator ..)
    (associator_naturality (f₁ := f₁) (f₂ := f₂) (f₃ := f₃))

theorem associatorInv_naturality_assoc (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) (f₃ : Homₜ X₃ Y₃)
    (h : Homₜ W (X₁ ⊗ₒₜ X₂ ⊗ₒₜ X₃)) :
    α⁻¹ₜ Y₁ Y₂ Y₃ ⊚ (f₁ ⊗ₘₜ f₂ ⊗ₘₜ f₃) ⊚ h = ((f₁ ⊗ₘₜ f₂) ⊗ₘₜ f₃) ⊚ α⁻¹ₜ X₁ X₂ X₃ ⊚ h := by
  rw [← comp_assoc, associatorInv_naturality (f₁ := f₁) (f₂ := f₂) (f₃ := f₃), comp_assoc]

theorem leftUnitorInv_naturality (f : Homₜ X Y) : λ⁻¹ₜ Y ⊚ f = (𝟙ₜ 𝟙_ₜ ⊗ₘₜ f) ⊚ λ⁻¹ₜ X :=
  naturality_inv (leftUnitor_comp_leftUnitorInv ..) (leftUnitorInv_comp_leftUnitor ..)
    (leftUnitor_naturality (f := f))

theorem rightUnitorInv_naturality (f : Homₜ X Y) : ρ⁻¹ₜ Y ⊚ f = (f ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) ⊚ ρ⁻¹ₜ X :=
  naturality_inv (rightUnitor_comp_rightUnitorInv ..) (rightUnitorInv_comp_rightUnitor ..)
    (rightUnitor_naturality (f := f))

/-- Tensoring with the unit on the left is conjugation by the left unitor (Mathlib's
`id_whiskerLeft`). -/
theorem unit_tensorHom (f : Homₜ X Y) : 𝟙ₜ 𝟙_ₜ ⊗ₘₜ f = λ⁻¹ₜ Y ⊚ f ⊚ λₜ X := by
  rw [← leftUnitor_naturality (f := f), leftUnitorInv_comp_leftUnitor_assoc]

/-- Tensoring with the unit on the right is conjugation by the right unitor (Mathlib's
`whiskerRight_id`). -/
theorem tensorHom_unit (f : Homₜ X Y) : f ⊗ₘₜ 𝟙ₜ 𝟙_ₜ = ρ⁻¹ₜ Y ⊚ f ⊚ ρₜ X := by
  rw [← rightUnitor_naturality (f := f), rightUnitorInv_comp_rightUnitor_assoc]

theorem unit_tensorHom_inj {f g : Homₜ X Y} : 𝟙ₜ 𝟙_ₜ ⊗ₘₜ f = 𝟙ₜ 𝟙_ₜ ⊗ₘₜ g ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [unit_tensorHom, unit_tensorHom] at h
  exact cancel_right_of_comp_eq_id (leftUnitor_comp_leftUnitorInv ..)
    (cancel_left_of_comp_eq_id (leftUnitor_comp_leftUnitorInv ..) h)

theorem tensorHom_unit_inj {f g : Homₜ X Y} : f ⊗ₘₜ 𝟙ₜ 𝟙_ₜ = g ⊗ₘₜ 𝟙ₜ 𝟙_ₜ ↔ f = g := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rw [tensorHom_unit, tensorHom_unit] at h
  exact cancel_right_of_comp_eq_id (rightUnitor_comp_rightUnitorInv ..)
    (cancel_left_of_comp_eq_id (rightUnitor_comp_rightUnitorInv ..) h)

/-- The triangle, with the inverse of the associator. -/
theorem triangle_inv (X Y : Objₜ) : (ρₜ X ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ X 𝟙_ₜ Y = 𝟙ₜ X ⊗ₘₜ λₜ Y := by
  rw [← triangle (X := X) (Y := Y), comp_assoc, associator_comp_associatorInv, comp_id]

/-- The left unitor of a tensor product (Kelly; Mathlib's `leftUnitor_whiskerRight`). -/
theorem leftUnitor_tensorHom_id (X Y : Objₜ) :
    λₜ X ⊗ₘₜ 𝟙ₜ Y = λₜ (X ⊗ₒₜ Y) ⊚ αₜ 𝟙_ₜ X Y := by
  apply unit_tensorHom_inj.1
  apply cancel_right_of_comp_eq_id
    (a := αₜ 𝟙_ₜ (𝟙_ₜ ⊗ₒₜ X) Y ⊚ (αₜ 𝟙_ₜ 𝟙_ₜ X ⊗ₘₜ 𝟙ₜ Y))
    (a' := (α⁻¹ₜ 𝟙_ₜ 𝟙_ₜ X ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ 𝟙_ₜ (𝟙_ₜ ⊗ₒₜ X) Y)
  · simp only [comp_assoc, tensorHom_comp_tensorHom_assoc, associator_comp_associatorInv,
      id_comp, id_tensorHom_id, associator_comp_associatorInv]
  · calc (𝟙ₜ 𝟙_ₜ ⊗ₘₜ λₜ X ⊗ₘₜ 𝟙ₜ Y) ⊚ αₜ 𝟙_ₜ (𝟙_ₜ ⊗ₒₜ X) Y ⊚ (αₜ 𝟙_ₜ 𝟙_ₜ X ⊗ₘₜ 𝟙ₜ Y)
        = αₜ 𝟙_ₜ X Y ⊚ ((ρₜ 𝟙_ₜ ⊗ₘₜ 𝟙ₜ X) ⊗ₘₜ 𝟙ₜ Y) := by
          rw [← comp_assoc, ← associator_naturality, comp_assoc, tensorHom_comp_tensorHom,
            triangle, id_comp]
      _ = (𝟙ₜ 𝟙_ₜ ⊗ₘₜ λₜ (X ⊗ₒₜ Y)) ⊚ αₜ 𝟙_ₜ 𝟙_ₜ (X ⊗ₒₜ Y) ⊚ αₜ (𝟙_ₜ ⊗ₒₜ 𝟙_ₜ) X Y := by
          rw [triangle_assoc, associator_naturality, id_tensorHom_id]
      _ = (𝟙ₜ 𝟙_ₜ ⊗ₘₜ λₜ (X ⊗ₒₜ Y) ⊚ αₜ 𝟙_ₜ X Y) ⊚ αₜ 𝟙_ₜ (𝟙_ₜ ⊗ₒₜ X) Y ⊚
          (αₜ 𝟙_ₜ 𝟙_ₜ X ⊗ₘₜ 𝟙ₜ Y) := by
          rw [← pentagon, tensorHom_comp_tensorHom_assoc, id_comp]

/-- The left unitor of a tensor product (Kelly; Mathlib's `leftUnitor_tensor_hom`). -/
theorem leftUnitor_tensor (X Y : Objₜ) :
    λₜ (X ⊗ₒₜ Y) = (λₜ X ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ 𝟙_ₜ X Y := by
  rw [leftUnitor_tensorHom_id, comp_assoc, associator_comp_associatorInv, comp_id]

/-- The right unitor of a tensor product (Kelly; Mathlib's `rightUnitor_tensor_hom`). -/
theorem rightUnitor_tensor (X Y : Objₜ) :
    ρₜ (X ⊗ₒₜ Y) = (𝟙ₜ X ⊗ₘₜ ρₜ Y) ⊚ αₜ X Y 𝟙_ₜ := by
  apply tensorHom_unit_inj.1
  apply cancel_left_of_comp_eq_id (associatorInv_comp_associator (X := X) (Y := Y) (Z := 𝟙_ₜ))
  calc αₜ X Y 𝟙_ₜ ⊚ (ρₜ (X ⊗ₒₜ Y) ⊗ₘₜ 𝟙ₜ 𝟙_ₜ)
      = (𝟙ₜ X ⊗ₘₜ 𝟙ₜ Y ⊗ₘₜ λₜ 𝟙_ₜ) ⊚ αₜ X Y (𝟙_ₜ ⊗ₒₜ 𝟙_ₜ) ⊚ αₜ (X ⊗ₒₜ Y) 𝟙_ₜ 𝟙_ₜ := by
        rw [← triangle, ← id_tensorHom_id, associator_naturality_assoc]
    _ = (𝟙ₜ X ⊗ₘₜ ρₜ Y ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) ⊚ αₜ X (Y ⊗ₒₜ 𝟙_ₜ) 𝟙_ₜ ⊚ (αₜ X Y 𝟙_ₜ ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) := by
        rw [← pentagon, tensorHom_comp_tensorHom_assoc, id_comp, triangle]
    _ = αₜ X Y 𝟙_ₜ ⊚ ((𝟙ₜ X ⊗ₘₜ ρₜ Y) ⊚ αₜ X Y 𝟙_ₜ ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) := by
        rw [← associator_naturality_assoc, tensorHom_comp_tensorHom, id_comp]

/-- The right unitor of a tensor product, with the inverse of the associator (Mathlib's
`whiskerLeft_rightUnitor`). -/
theorem id_tensorHom_rightUnitor (X Y : Objₜ) :
    𝟙ₜ X ⊗ₘₜ ρₜ Y = ρₜ (X ⊗ₒₜ Y) ⊚ α⁻¹ₜ X Y 𝟙_ₜ := by
  rw [rightUnitor_tensor, comp_assoc, associator_comp_associatorInv, comp_id]

/-- On the unit object, the two unitors agree (Kelly). -/
theorem unitors_equal : λₜ 𝟙_ₜ = ρₜ 𝟙_ₜ := by
  apply tensorHom_unit_inj.1
  have h : 𝟙ₜ 𝟙_ₜ ⊗ₘₜ λₜ 𝟙_ₜ = λₜ (𝟙_ₜ ⊗ₒₜ 𝟙_ₜ) := by
    rw [unit_tensorHom, leftUnitorInv_comp_leftUnitor_assoc]
  rw [← triangle, h, leftUnitor_tensorHom_id]

theorem unitors_inv_equal : λ⁻¹ₜ 𝟙_ₜ = ρ⁻¹ₜ 𝟙_ₜ :=
  left_inv_eq_right_inv (f := λₜ 𝟙_ₜ) (leftUnitorInv_comp_leftUnitor ..)
    (by rw [unitors_equal, rightUnitor_comp_rightUnitorInv])

section

attribute [local instance] toCategory

/-- The monoidal structure of `toCategory`, with the whiskerings `X ◁ f = 𝟙ₜ X ⊗ₘₜ f` and
`f ▷ Y = f ⊗ₘₜ 𝟙ₜ Y`. A definition, not an instance, like `toCategory`. -/
@[instance_reducible] noncomputable def toMonoidalCategory : MonoidalCategory Objₜ where
  tensorObj X Y := X ⊗ₒₜ Y
  whiskerLeft X _ _ f := 𝟙ₜ X ⊗ₘₜ f
  whiskerRight f Y := f ⊗ₘₜ 𝟙ₜ Y
  tensorHom f g := f ⊗ₘₜ g
  tensorUnit := 𝟙_ₜ
  associator X Y Z := ⟨αₜ X Y Z, α⁻¹ₜ X Y Z,
    associatorInv_comp_associator (X := X) (Y := Y) (Z := Z),
    associator_comp_associatorInv (X := X) (Y := Y) (Z := Z)⟩
  leftUnitor X := ⟨λₜ X, λ⁻¹ₜ X, leftUnitorInv_comp_leftUnitor (X := X),
    leftUnitor_comp_leftUnitorInv (X := X)⟩
  rightUnitor X := ⟨ρₜ X, ρ⁻¹ₜ X, rightUnitorInv_comp_rightUnitor (X := X),
    rightUnitor_comp_rightUnitorInv (X := X)⟩
  tensorHom_def f g := tensorHom_def (f := f) (g := g)
  id_tensorHom_id X Y := id_tensorHom_id (X := X) (Y := Y)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    tensorHom_comp_tensorHom (g₁ := g₁) (g₂ := g₂) (f₁ := f₁) (f₂ := f₂)
  whiskerLeft_id X Y := id_tensorHom_id (X := X) (Y := Y)
  id_whiskerRight X Y := id_tensorHom_id (X := X) (Y := Y)
  associator_naturality f₁ f₂ f₃ := associator_naturality (f₁ := f₁) (f₂ := f₂) (f₃ := f₃)
  leftUnitor_naturality f := leftUnitor_naturality (f := f)
  rightUnitor_naturality f := rightUnitor_naturality (f := f)
  pentagon W X Y Z := (comp_assoc ..).trans (pentagon (W := W) (X := X) (Y := Y) (Z := Z))
  triangle X Y := triangle (X := X) (Y := Y)

end

/-! ## Signature: symmetric -/

local notation "βₜ" => Equiv.prodComm

/-! ## Axioms: symmetric -/

/-- The braiding is natural. -/
theorem braiding_naturality {X X' Y Y' : Objₜ} (f : Homₜ X X') (g : Homₜ Y Y') :
    βₜ X' Y' ⊚ (f ⊗ₘₜ g) = (g ⊗ₘₜ f) ⊚ βₜ X Y :=
  Equiv.ext fun ⟨_, _⟩ => rfl

/-- The hexagon: braiding `X` past `Y ⊗ Z` is braiding it past `Y`, then past `Z`. -/
theorem hexagon_forward (X Y Z : Objₜ) :
    αₜ Y Z X ⊚ βₜ X (Y ⊗ₒₜ Z) ⊚ αₜ X Y Z =
      (𝟙ₜ Y ⊗ₘₜ βₜ X Z) ⊚ αₜ Y X Z ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Z) :=
  Equiv.ext fun ⟨⟨_, _⟩, _⟩ => rfl

/-- The braiding is its own inverse. -/
@[simp] theorem symmetry (X Y : Objₜ) : βₜ Y X ⊚ βₜ X Y = 𝟙ₜ (X ⊗ₒₜ Y) :=
  Equiv.ext fun ⟨_, _⟩ => rfl

/-! ## Derived: symmetric -/

@[simp] theorem symmetry_assoc (h : Homₜ W (X ⊗ₒₜ Y)) : βₜ Y X ⊚ βₜ X Y ⊚ h = h := by
  rw [← comp_assoc, symmetry, id_comp]

theorem braiding_naturality_assoc (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ W (X ⊗ₒₜ Y)) :
    βₜ X' Y' ⊚ (f ⊗ₘₜ g) ⊚ h = (g ⊗ₘₜ f) ⊚ βₜ X Y ⊚ h := by
  rw [← comp_assoc, braiding_naturality (f := f) (g := g), comp_assoc]

/-- The second hexagon, from the first and the symmetry. -/
theorem hexagon_reverse (X Y Z : Objₜ) :
    α⁻¹ₜ Z X Y ⊚ βₜ (X ⊗ₒₜ Y) Z ⊚ α⁻¹ₜ X Y Z =
      (βₜ X Z ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ X Z Y ⊚ (𝟙ₜ X ⊗ₘₜ βₜ Y Z) := by
  apply left_inv_eq_right_inv (f := αₜ X Y Z ⊚ βₜ Z (X ⊗ₒₜ Y) ⊚ αₜ Z X Y)
  · simp only [comp_assoc, associatorInv_comp_associator_assoc, symmetry_assoc,
      associatorInv_comp_associator]
  · rw [hexagon_forward (X := Z) (Y := X) (Z := Y)]
    simp only [comp_assoc, tensorHom_comp_tensorHom_assoc, symmetry, id_comp, id_tensorHom_id,
      associator_comp_associatorInv_assoc, tensorHom_comp_tensorHom]

/-- The braiding of `X` with a tensor product (Mathlib's `braiding_tensor_right_hom`). -/
theorem braiding_tensor_right (X Y Z : Objₜ) :
    βₜ X (Y ⊗ₒₜ Z) =
      α⁻¹ₜ Y Z X ⊚ (𝟙ₜ Y ⊗ₘₜ βₜ X Z) ⊚ αₜ Y X Z ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Z) ⊚ α⁻¹ₜ X Y Z := by
  calc βₜ X (Y ⊗ₒₜ Z) = α⁻¹ₜ Y Z X ⊚ (αₜ Y Z X ⊚ βₜ X (Y ⊗ₒₜ Z) ⊚ αₜ X Y Z) ⊚ α⁻¹ₜ X Y Z := by
        simp only [comp_assoc, associatorInv_comp_associator_assoc, associator_comp_associatorInv,
          comp_id]
    _ = _ := by rw [hexagon_forward (X := X) (Y := Y) (Z := Z)]; simp only [comp_assoc]

/-- The braiding of a tensor product with `Z` (Mathlib's `braiding_tensor_left_hom`). -/
theorem braiding_tensor_left (X Y Z : Objₜ) :
    βₜ (X ⊗ₒₜ Y) Z =
      αₜ Z X Y ⊚ (βₜ X Z ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ X Z Y ⊚ (𝟙ₜ X ⊗ₘₜ βₜ Y Z) ⊚ αₜ X Y Z := by
  calc βₜ (X ⊗ₒₜ Y) Z = αₜ Z X Y ⊚ (α⁻¹ₜ Z X Y ⊚ βₜ (X ⊗ₒₜ Y) Z ⊚ α⁻¹ₜ X Y Z) ⊚ αₜ X Y Z := by
        simp only [comp_assoc, associator_comp_associatorInv_assoc, associatorInv_comp_associator,
          comp_id]
    _ = _ := by rw [hexagon_reverse (X := X) (Y := Y) (Z := Z)]; simp only [comp_assoc]

/-- The Yang–Baxter equation: the two ways of reversing `X ⊗ Y ⊗ Z` by braidings agree. -/
theorem yang_baxter (X Y Z : Objₜ) :
    αₜ Z Y X ⊚ (βₜ Y Z ⊗ₘₜ 𝟙ₜ X) ⊚ α⁻¹ₜ Y Z X ⊚ (𝟙ₜ Y ⊗ₘₜ βₜ X Z) ⊚ αₜ Y X Z ⊚
        (βₜ X Y ⊗ₘₜ 𝟙ₜ Z) ⊚ α⁻¹ₜ X Y Z =
      (𝟙ₜ Z ⊗ₘₜ βₜ X Y) ⊚ αₜ Z X Y ⊚ (βₜ X Z ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ X Z Y ⊚ (𝟙ₜ X ⊗ₘₜ βₜ Y Z) := by
  calc _ = αₜ Z Y X ⊚ (βₜ Y Z ⊗ₘₜ 𝟙ₜ X) ⊚ βₜ X (Y ⊗ₒₜ Z) := by
        rw [braiding_tensor_right (X := X) (Y := Y) (Z := Z)]
    _ = αₜ Z Y X ⊚ βₜ X (Z ⊗ₒₜ Y) ⊚ (𝟙ₜ X ⊗ₘₜ βₜ Y Z) := by
        rw [braiding_naturality (f := 𝟙ₜ X) (g := βₜ Y Z)]
    _ = _ := by
        rw [braiding_tensor_right (X := X) (Y := Z) (Z := Y)]
        simp only [comp_assoc, associator_comp_associatorInv_assoc]

/-- The braiding with the unit, then the left unitor, is the right unitor (Mathlib's
`braiding_leftUnitor`). -/
theorem braiding_leftUnitor (X : Objₜ) : λₜ X ⊚ βₜ X 𝟙_ₜ = ρₜ X := by
  apply tensorHom_unit_inj.1
  have h : αₜ 𝟙_ₜ X 𝟙_ₜ ⊚ (βₜ X 𝟙_ₜ ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) =
      (𝟙ₜ 𝟙_ₜ ⊗ₘₜ βₜ 𝟙_ₜ X) ⊚ αₜ 𝟙_ₜ 𝟙_ₜ X ⊚ βₜ X (𝟙_ₜ ⊗ₒₜ 𝟙_ₜ) ⊚ αₜ X 𝟙_ₜ 𝟙_ₜ := by
    rw [hexagon_forward (X := X) (Y := 𝟙_ₜ) (Z := 𝟙_ₜ), tensorHom_comp_tensorHom_assoc, symmetry,
      id_comp, id_tensorHom_id, id_comp]
  calc λₜ X ⊚ βₜ X 𝟙_ₜ ⊗ₘₜ 𝟙ₜ 𝟙_ₜ
      = λₜ (X ⊗ₒₜ 𝟙_ₜ) ⊚ αₜ 𝟙_ₜ X 𝟙_ₜ ⊚ (βₜ X 𝟙_ₜ ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) := by
        rw [← comp_assoc, ← leftUnitor_tensorHom_id, tensorHom_comp_tensorHom, id_comp]
    _ = βₜ 𝟙_ₜ X ⊚ (λₜ 𝟙_ₜ ⊗ₘₜ 𝟙ₜ X) ⊚ βₜ X (𝟙_ₜ ⊗ₒₜ 𝟙_ₜ) ⊚ αₜ X 𝟙_ₜ 𝟙_ₜ := by
        rw [h, leftUnitor_tensorHom_id, ← comp_assoc (h := λₜ (X ⊗ₒₜ 𝟙_ₜ)),
          leftUnitor_naturality]
        simp only [comp_assoc]
    _ = ρₜ X ⊗ₘₜ 𝟙ₜ 𝟙_ₜ := by
        rw [← braiding_naturality_assoc, symmetry_assoc, triangle]

/-- The braiding with the unit, then the right unitor, is the left unitor (Mathlib's
`braiding_rightUnitor`). -/
theorem braiding_rightUnitor (X : Objₜ) : ρₜ X ⊚ βₜ 𝟙_ₜ X = λₜ X := by
  rw [← braiding_leftUnitor, comp_assoc, symmetry, comp_id]

theorem braiding_unit_left (X : Objₜ) : βₜ 𝟙_ₜ X = ρ⁻¹ₜ X ⊚ λₜ X := by
  rw [← braiding_rightUnitor, rightUnitorInv_comp_rightUnitor_assoc]

theorem braiding_unit_right (X : Objₜ) : βₜ X 𝟙_ₜ = λ⁻¹ₜ X ⊚ ρₜ X := by
  rw [← braiding_leftUnitor, leftUnitorInv_comp_leftUnitor_assoc]

section

attribute [local instance] toCategory toMonoidalCategory

/-- The symmetric structure of `toMonoidalCategory`. A definition, not an instance, like
`toCategory`. -/
@[instance_reducible] noncomputable def toSymmetricCategory : SymmetricCategory Objₜ where
  braiding X Y := ⟨βₜ X Y, βₜ Y X, symmetry (X := X) (Y := Y), symmetry (X := Y) (Y := X)⟩
  braiding_naturality_right X _ _ f := braiding_naturality (f := 𝟙ₜ X) (g := f)
  braiding_naturality_left f Z := braiding_naturality (f := f) (g := 𝟙ₜ Z)
  hexagon_forward X Y Z := (comp_assoc ..).trans
    ((hexagon_forward (X := X) (Y := Y) (Z := Z)).trans (comp_assoc ..).symm)
  hexagon_reverse X Y Z := (comp_assoc ..).trans
    ((hexagon_reverse (X := X) (Y := Y) (Z := Z)).trans (comp_assoc ..).symm)
  symmetry X Y := symmetry (X := X) (Y := Y)

end

/-! ## Signature: distributivity -/

local infixr:65 " ⊕ₒₜ " => Sum
local infixr:65 " ⊕ₘₜ " => Equiv.sumCongr
local notation "δₜ" => Equiv.prodSumDistrib
local notation "δ⁻¹ₜ " X:max Y:max Z:max => Equiv.symm (Equiv.prodSumDistrib X Y Z)

/-! ## Axioms: distributivity -/

@[simp] theorem id_sumHom_id (X Y : Objₜ) : 𝟙ₜ X ⊕ₘₜ 𝟙ₜ Y = 𝟙ₜ (X ⊕ₒₜ Y) :=
  Equiv.sumCongr_refl

@[simp] theorem sumHom_comp_sumHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Objₜ} (g₁ : Homₜ Y₁ Z₁) (g₂ : Homₜ Y₂ Z₂)
    (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) :
    (g₁ ⊕ₘₜ g₂) ⊚ (f₁ ⊕ₘₜ f₂) = (g₁ ⊚ f₁) ⊕ₘₜ (g₂ ⊚ f₂) :=
  Equiv.sumCongr_trans f₁ f₂ g₁ g₂

@[simp] theorem distribInv_comp_distrib (X Y Z : Objₜ) :
    δ⁻¹ₜ X Y Z ⊚ δₜ X Y Z = 𝟙ₜ (X ⊗ₒₜ (Y ⊕ₒₜ Z)) :=
  Equiv.self_trans_symm _

@[simp] theorem distrib_comp_distribInv (X Y Z : Objₜ) :
    δₜ X Y Z ⊚ δ⁻¹ₜ X Y Z = 𝟙ₜ ((X ⊗ₒₜ Y) ⊕ₒₜ (X ⊗ₒₜ Z)) :=
  Equiv.symm_trans_self _

/-- The distributor is natural. -/
theorem distrib_naturality {X X' Y Y' Z Z' : Objₜ} (f : Homₜ X X') (g : Homₜ Y Y')
    (h : Homₜ Z Z') :
    δₜ X' Y' Z' ⊚ (f ⊗ₘₜ (g ⊕ₘₜ h)) = ((f ⊗ₘₜ g) ⊕ₘₜ (f ⊗ₘₜ h)) ⊚ δₜ X Y Z :=
  Equiv.ext <| by rintro ⟨_, _ | _⟩ <;> rfl

/-- Distributing the unit object is the left unitor (a Laplaza axiom). -/
theorem distrib_leftUnitor (Y Z : Objₜ) : (λₜ Y ⊕ₘₜ λₜ Z) ⊚ δₜ 𝟙_ₜ Y Z = λₜ (Y ⊕ₒₜ Z) :=
  Equiv.ext <| by rintro ⟨_, _ | _⟩ <;> rfl

/-- Distributing a tensor product is distributing each factor in turn (a Laplaza axiom). -/
theorem distrib_associator (X Y Z W : Objₜ) :
    (αₜ X Y Z ⊕ₘₜ αₜ X Y W) ⊚ δₜ (X ⊗ₒₜ Y) Z W =
      δₜ X (Y ⊗ₒₜ Z) (Y ⊗ₒₜ W) ⊚ (𝟙ₜ X ⊗ₘₜ δₜ Y Z W) ⊚ αₜ X Y (Z ⊕ₒₜ W) :=
  Equiv.ext <| by rintro ⟨⟨_, _⟩, _ | _⟩ <;> rfl

/-! ## Derived: distributivity -/

@[simp] theorem sumHom_comp_sumHom_assoc (g₁ : Homₜ Y₁ Z₁) (g₂ : Homₜ Y₂ Z₂) (f₁ : Homₜ X₁ Y₁)
    (f₂ : Homₜ X₂ Y₂) (h : Homₜ W (X₁ ⊕ₒₜ X₂)) :
    (g₁ ⊕ₘₜ g₂) ⊚ (f₁ ⊕ₘₜ f₂) ⊚ h = ((g₁ ⊚ f₁) ⊕ₘₜ (g₂ ⊚ f₂)) ⊚ h := by
  rw [← comp_assoc, sumHom_comp_sumHom]

@[simp] theorem distribInv_comp_distrib_assoc (h : Homₜ W (X ⊗ₒₜ (Y ⊕ₒₜ Z))) :
    δ⁻¹ₜ X Y Z ⊚ δₜ X Y Z ⊚ h = h := by
  rw [← comp_assoc, distribInv_comp_distrib, id_comp]

@[simp] theorem distrib_comp_distribInv_assoc (h : Homₜ W ((X ⊗ₒₜ Y) ⊕ₒₜ (X ⊗ₒₜ Z))) :
    δₜ X Y Z ⊚ δ⁻¹ₜ X Y Z ⊚ h = h := by
  rw [← comp_assoc, distrib_comp_distribInv, id_comp]

theorem distribInv_naturality (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ Z Z') :
    δ⁻¹ₜ X' Y' Z' ⊚ ((f ⊗ₘₜ g) ⊕ₘₜ (f ⊗ₘₜ h)) = (f ⊗ₘₜ (g ⊕ₘₜ h)) ⊚ δ⁻¹ₜ X Y Z :=
  naturality_inv (distrib_comp_distribInv ..) (distribInv_comp_distrib ..)
    (distrib_naturality (f := f) (g := g) (h := h))

theorem leftUnitorInv_distrib (Y Z : Objₜ) :
    δₜ 𝟙_ₜ Y Z ⊚ λ⁻¹ₜ (Y ⊕ₒₜ Z) = λ⁻¹ₜ Y ⊕ₘₜ λ⁻¹ₜ Z :=
  (left_inv_eq_right_inv (f := λₜ Y ⊕ₘₜ λₜ Z)
    (by rw [sumHom_comp_sumHom, leftUnitorInv_comp_leftUnitor, leftUnitorInv_comp_leftUnitor,
      id_sumHom_id])
    (by rw [← comp_assoc, distrib_leftUnitor (Y := Y) (Z := Z),
      leftUnitor_comp_leftUnitorInv])).symm

/-- The right distributor `(X ⊕ Y) ⊗ Z ⟶ (X ⊗ Z) ⊕ (Y ⊗ Z)`, through the braiding. -/
noncomputable def distribRight (X Y Z : Objₜ) : Homₜ ((X ⊕ₒₜ Y) ⊗ₒₜ Z) ((X ⊗ₒₜ Z) ⊕ₒₜ (Y ⊗ₒₜ Z)) :=
  (βₜ Z X ⊕ₘₜ βₜ Z Y) ⊚ δₜ Z X Y ⊚ βₜ (X ⊕ₒₜ Y) Z

/-- The inverse of the right distributor. -/
noncomputable def distribRightInv (X Y Z : Objₜ) :
    Homₜ ((X ⊗ₒₜ Z) ⊕ₒₜ (Y ⊗ₒₜ Z)) ((X ⊕ₒₜ Y) ⊗ₒₜ Z) :=
  βₜ Z (X ⊕ₒₜ Y) ⊚ δ⁻¹ₜ Z X Y ⊚ (βₜ X Z ⊕ₘₜ βₜ Y Z)

@[simp] theorem distribRightInv_comp_distribRight (X Y Z : Objₜ) :
    distribRightInv X Y Z ⊚ distribRight X Y Z = 𝟙ₜ ((X ⊕ₒₜ Y) ⊗ₒₜ Z) := by
  simp only [distribRight, distribRightInv, comp_assoc, sumHom_comp_sumHom_assoc, symmetry,
    id_sumHom_id, id_comp, distribInv_comp_distrib_assoc, symmetry]

@[simp] theorem distribRight_comp_distribRightInv (X Y Z : Objₜ) :
    distribRight X Y Z ⊚ distribRightInv X Y Z = 𝟙ₜ ((X ⊗ₒₜ Z) ⊕ₒₜ (Y ⊗ₒₜ Z)) := by
  simp only [distribRight, distribRightInv, comp_assoc, symmetry_assoc,
    distrib_comp_distribInv_assoc, sumHom_comp_sumHom, symmetry, id_sumHom_id]

theorem distribRight_naturality (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ Z Z') :
    distribRight X' Y' Z' ⊚ ((f ⊕ₘₜ g) ⊗ₘₜ h) = ((f ⊗ₘₜ h) ⊕ₘₜ (g ⊗ₘₜ h)) ⊚ distribRight X Y Z := by
  simp only [distribRight, comp_assoc]
  rw [braiding_naturality (f := f ⊕ₘₜ g) (g := h), ← comp_assoc (h := δₜ Z' X' Y'),
    distrib_naturality (f := h) (g := f) (h := g)]
  simp only [comp_assoc, sumHom_comp_sumHom_assoc, braiding_naturality]

end StructureTemplate.Examples.EquivProdSum
