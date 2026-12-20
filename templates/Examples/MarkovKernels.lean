import Mathlib.Probability.Kernel.Category.Stoch

/-!
# Example: the copy-discard template instantiated for Markov kernels (`Stoch`)

Generated from `StructureTemplates/CopyDiscard.lean`: the signature points at the operations of
Mathlib's category `Stoch` of measurable spaces and Markov kernels, through its `MarkovCategory`
instance (copy and discard are `ProbabilityTheory.Kernel.copy` and `Kernel.discard`, the tensor
product of morphisms is the parallel composition `∥ₖ`), the axioms are theorems proved from
Mathlib's lemmas (the whiskerings `X ◁ f` and `f ▷ Y` are `𝟙 X ⊗ₘ f` and `f ⊗ₘ 𝟙 Y` by
`id_tensorHom` and `tensorHom_id`), and every other line is the template's, unchanged, except that
the definitions building Mathlib's structures (`toCategory`, …, `toMarkovCategory`) are dropped:
`Stoch` has them already. The proofs use only Mathlib's classes, so they hold in every Markov
category, and every block but the Markov one holds for s-finite kernels (`SFinKer`). Together with
those definitions in the template, this checks that the template's axioms are equivalent to
Mathlib's classes.
-/

namespace StructureTemplate.Examples.MarkovKernels

open CategoryTheory

/-! ## Signature -/

local notation "Objₜ" => Stoch
local notation "Homₜ" => Quiver.Hom
local notation:80 g:81 " ⊚ " f:80 => CategoryStruct.comp f g
local notation "𝟙ₜ" => CategoryStruct.id
local infixr:70 " ⊗ₒₜ " => MonoidalCategoryStruct.tensorObj
local infixr:70 " ⊗ₘₜ " => MonoidalCategoryStruct.tensorHom
local notation "𝟙_ₜ" => MonoidalCategoryStruct.tensorUnit Stoch
local notation "αₜ " X:max Y:max Z:max => Iso.hom (MonoidalCategoryStruct.associator X Y Z)
local notation "α⁻¹ₜ " X:max Y:max Z:max => Iso.inv (MonoidalCategoryStruct.associator X Y Z)
local notation "λₜ " X:max => Iso.hom (MonoidalCategoryStruct.leftUnitor X)
local notation "λ⁻¹ₜ " X:max => Iso.inv (MonoidalCategoryStruct.leftUnitor X)
local notation "ρₜ " X:max => Iso.hom (MonoidalCategoryStruct.rightUnitor X)
local notation "ρ⁻¹ₜ " X:max => Iso.inv (MonoidalCategoryStruct.rightUnitor X)

/-! ## Axioms: category -/

theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  (Category.assoc f g h).symm

@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  Category.comp_id f

@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  Category.id_comp f

/-! ## Axioms: monoidal -/

/-- The tensor product of two identities is an identity. -/
@[simp] theorem id_tensorHom_id (X Y : Objₜ) : 𝟙ₜ X ⊗ₘₜ 𝟙ₜ Y = 𝟙ₜ (X ⊗ₒₜ Y) :=
  MonoidalCategory.id_tensorHom_id X Y

/-- The tensor product of morphisms commutes with composition (interchange law). -/
@[simp] theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Objₜ} (g₁ : Homₜ Y₁ Z₁)
    (g₂ : Homₜ Y₂ Z₂) (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) :
    (g₁ ⊗ₘₜ g₂) ⊚ (f₁ ⊗ₘₜ f₂) = (g₁ ⊚ f₁) ⊗ₘₜ (g₂ ⊚ f₂) :=
  MonoidalCategory.tensorHom_comp_tensorHom f₁ f₂ g₁ g₂

@[simp] theorem associatorInv_comp_associator (X Y Z : Objₜ) :
    α⁻¹ₜ X Y Z ⊚ αₜ X Y Z = 𝟙ₜ ((X ⊗ₒₜ Y) ⊗ₒₜ Z) :=
  Iso.hom_inv_id _

@[simp] theorem associator_comp_associatorInv (X Y Z : Objₜ) :
    αₜ X Y Z ⊚ α⁻¹ₜ X Y Z = 𝟙ₜ (X ⊗ₒₜ Y ⊗ₒₜ Z) :=
  Iso.inv_hom_id _

@[simp] theorem leftUnitorInv_comp_leftUnitor (X : Objₜ) : λ⁻¹ₜ X ⊚ λₜ X = 𝟙ₜ (𝟙_ₜ ⊗ₒₜ X) :=
  Iso.hom_inv_id _

@[simp] theorem leftUnitor_comp_leftUnitorInv (X : Objₜ) : λₜ X ⊚ λ⁻¹ₜ X = 𝟙ₜ X :=
  Iso.inv_hom_id _

@[simp] theorem rightUnitorInv_comp_rightUnitor (X : Objₜ) : ρ⁻¹ₜ X ⊚ ρₜ X = 𝟙ₜ (X ⊗ₒₜ 𝟙_ₜ) :=
  Iso.hom_inv_id _

@[simp] theorem rightUnitor_comp_rightUnitorInv (X : Objₜ) : ρₜ X ⊚ ρ⁻¹ₜ X = 𝟙ₜ X :=
  Iso.inv_hom_id _

/-- The associator is natural. -/
theorem associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Objₜ} (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂)
    (f₃ : Homₜ X₃ Y₃) :
    αₜ Y₁ Y₂ Y₃ ⊚ ((f₁ ⊗ₘₜ f₂) ⊗ₘₜ f₃) = (f₁ ⊗ₘₜ f₂ ⊗ₘₜ f₃) ⊚ αₜ X₁ X₂ X₃ :=
  MonoidalCategory.associator_naturality f₁ f₂ f₃

/-- The left unitor is natural. -/
theorem leftUnitor_naturality {X Y : Objₜ} (f : Homₜ X Y) : λₜ Y ⊚ (𝟙ₜ 𝟙_ₜ ⊗ₘₜ f) = f ⊚ λₜ X := by
  rw [MonoidalCategory.id_tensorHom]
  exact MonoidalCategory.leftUnitor_naturality f

/-- The right unitor is natural. -/
theorem rightUnitor_naturality {X Y : Objₜ} (f : Homₜ X Y) : ρₜ Y ⊚ (f ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) = f ⊚ ρₜ X := by
  rw [MonoidalCategory.tensorHom_id]
  exact MonoidalCategory.rightUnitor_naturality f

/-- The pentagon: the two ways from `((W ⊗ X) ⊗ Y) ⊗ Z` to `W ⊗ (X ⊗ (Y ⊗ Z))` agree. -/
@[simp] theorem pentagon (W X Y Z : Objₜ) :
    (𝟙ₜ W ⊗ₘₜ αₜ X Y Z) ⊚ αₜ W (X ⊗ₒₜ Y) Z ⊚ (αₜ W X Y ⊗ₘₜ 𝟙ₜ Z) =
      αₜ W X (Y ⊗ₒₜ Z) ⊚ αₜ (W ⊗ₒₜ X) Y Z := by
  simpa only [Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    MonoidalCategory.pentagon W X Y Z

/-- The triangle: the two ways from `(X ⊗ 𝟙_) ⊗ Y` to `X ⊗ Y` agree. -/
@[simp] theorem triangle (X Y : Objₜ) : (𝟙ₜ X ⊗ₘₜ λₜ Y) ⊚ αₜ X 𝟙_ₜ Y = ρₜ X ⊗ₘₜ 𝟙ₜ Y := by
  simpa only [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    MonoidalCategory.triangle X Y

variable {V W X Y Z X' Y' Z' X₁ X₂ X₃ Y₁ Y₂ Y₃ Z₁ Z₂ : Objₜ}

/-! ## Derived: category -/

/-- A left inverse and a right inverse of the same morphism are equal. -/
theorem left_inv_eq_right_inv {f : Homₜ X Y} {g g' : Homₜ Y X} (hg : g ⊚ f = 𝟙ₜ X)
    (hg' : f ⊚ g' = 𝟙ₜ Y) : g = g' := by
  rw [← comp_id (f := g), ← hg', ← comp_assoc, hg, id_comp]

/-- A naturality square whose vertical sides are isomorphisms gives the square of the inverses. -/
theorem naturality_inv {f : Homₜ X Y} {g : Homₜ X' Y'} {a : Homₜ X X'} {a' : Homₜ X' X}
    {b : Homₜ Y Y'} {b' : Homₜ Y' Y} (ha : a ⊚ a' = 𝟙ₜ X') (hb : b' ⊚ b = 𝟙ₜ Y)
    (h : b ⊚ f = g ⊚ a) : b' ⊚ g = f ⊚ a' := by
  rw [← comp_id (f := g), ← ha, ← comp_assoc (h := g), ← h, comp_assoc, ← comp_assoc (h := b'),
    hb, id_comp]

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

/-- The tensor product of two morphisms, one factor at a time (Mathlib's `tensorHom_def`). -/
theorem tensorHom_def (f : Homₜ X X') (g : Homₜ Y Y') :
    f ⊗ₘₜ g = (𝟙ₜ X' ⊗ₘₜ g) ⊚ (f ⊗ₘₜ 𝟙ₜ Y) := by
  rw [tensorHom_comp_tensorHom, id_comp, comp_id]

/-- The tensor product of two morphisms, one factor at a time, in the other order. -/
theorem tensorHom_def' (f : Homₜ X X') (g : Homₜ Y Y') :
    f ⊗ₘₜ g = (f ⊗ₘₜ 𝟙ₜ Y') ⊚ (𝟙ₜ X ⊗ₘₜ g) := by
  rw [tensorHom_comp_tensorHom, id_comp, comp_id]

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

/-! ## Signature: symmetric -/

local notation "βₜ " X:max Y:max => Iso.hom (BraidedCategory.braiding X Y)

/-! ## Axioms: symmetric -/

/-- The braiding is natural. -/
theorem braiding_naturality {X X' Y Y' : Objₜ} (f : Homₜ X X') (g : Homₜ Y Y') :
    βₜ X' Y' ⊚ (f ⊗ₘₜ g) = (g ⊗ₘₜ f) ⊚ βₜ X Y :=
  BraidedCategory.braiding_naturality f g

/-- The hexagon: braiding `X` past `Y ⊗ Z` is braiding it past `Y`, then past `Z`. -/
theorem hexagon_forward (X Y Z : Objₜ) :
    αₜ Y Z X ⊚ βₜ X (Y ⊗ₒₜ Z) ⊚ αₜ X Y Z =
      (𝟙ₜ Y ⊗ₘₜ βₜ X Z) ⊚ αₜ Y X Z ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Z) := by
  simpa only [Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    BraidedCategory.hexagon_forward X Y Z

/-- The braiding is its own inverse. -/
@[simp] theorem symmetry (X Y : Objₜ) : βₜ Y X ⊚ βₜ X Y = 𝟙ₜ (X ⊗ₒₜ Y) :=
  SymmetricCategory.symmetry X Y

/-! ## Derived: symmetric -/

@[simp] theorem symmetry_assoc (h : Homₜ W (X ⊗ₒₜ Y)) : βₜ Y X ⊚ βₜ X Y ⊚ h = h := by
  rw [← comp_assoc, symmetry, id_comp]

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

/-! ## Signature: copy-discard -/

local notation "Δₜ " X:max =>
  (ComonObj.comul : Quiver.Hom X (MonoidalCategoryStruct.tensorObj X X))
local notation "εₜ " X:max =>
  (ComonObj.counit : Quiver.Hom X (MonoidalCategoryStruct.tensorUnit Stoch))

/-! ## Axioms: copy-discard -/

/-- Copying, then discarding the first copy, does nothing (up to the left unitor). -/
@[simp] theorem counit_comul (X : Objₜ) : (εₜ X ⊗ₘₜ 𝟙ₜ X) ⊚ Δₜ X = λ⁻¹ₜ X :=
  by simpa only [MonoidalCategory.tensorHom_id] using ComonObj.counit_comul X

/-- Copying, then discarding the second copy, does nothing (up to the right unitor). -/
@[simp] theorem comul_counit (X : Objₜ) : (𝟙ₜ X ⊗ₘₜ εₜ X) ⊚ Δₜ X = ρ⁻¹ₜ X :=
  by simpa only [MonoidalCategory.id_tensorHom] using ComonObj.comul_counit X

/-- Copying is coassociative. -/
theorem comul_assoc (X : Objₜ) :
    (𝟙ₜ X ⊗ₘₜ Δₜ X) ⊚ Δₜ X = αₜ X X X ⊚ (Δₜ X ⊗ₘₜ 𝟙ₜ X) ⊚ Δₜ X := by
  simpa only [Category.assoc, MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using
    ComonObj.comul_assoc X

/-- Copying is commutative: swapping the two copies does nothing. -/
@[simp] theorem comul_comm (X : Objₜ) : βₜ X X ⊚ Δₜ X = Δₜ X :=
  IsCommComonObj.comul_comm X

/-- Copying a tensor product is copying each factor, then exchanging the two middle factors. -/
theorem copy_tensor (X Y : Objₜ) :
    Δₜ (X ⊗ₒₜ Y) = α⁻¹ₜ X Y (X ⊗ₒₜ Y) ⊚ (𝟙ₜ X ⊗ₘₜ (αₜ Y X Y ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ X Y Y)) ⊚
      αₜ X X (Y ⊗ₒₜ Y) ⊚ (Δₜ X ⊗ₘₜ Δₜ Y) := by
  rw [CopyDiscardCategory.copy_tensor]
  simp only [MonoidalCategory.tensorμ, Category.assoc, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom, MonoidalCategory.whiskerLeft_comp]

/-- Discarding a tensor product is discarding each factor. -/
theorem discard_tensor (X Y : Objₜ) : εₜ (X ⊗ₒₜ Y) = λₜ 𝟙_ₜ ⊚ (εₜ X ⊗ₘₜ εₜ Y) :=
  CopyDiscardCategory.discard_tensor X Y

/-- Discarding the unit object does nothing. -/
@[simp] theorem discard_unit : εₜ 𝟙_ₜ = 𝟙ₜ 𝟙_ₜ :=
  CopyDiscardCategory.discard_unit

/-! ## Derived: copy-discard -/

/-- Copying the unit object is the inverse of its left unitor (a field of Mathlib's class). -/
theorem copy_unit : Δₜ 𝟙_ₜ = λ⁻¹ₜ 𝟙_ₜ := by
  rw [← counit_comul (X := 𝟙_ₜ), discard_unit, id_tensorHom_id, id_comp]

/-- Copying the unit object is the inverse of its right unitor. -/
theorem copy_unit' : Δₜ 𝟙_ₜ = ρ⁻¹ₜ 𝟙_ₜ := by
  rw [← comul_counit (X := 𝟙_ₜ), discard_unit, id_tensorHom_id, id_comp]

/-- On the unit object the two unitors agree (Kelly's lemma, here from the copy of the unit). -/
theorem unitors_inv_equal : λ⁻¹ₜ 𝟙_ₜ = ρ⁻¹ₜ 𝟙_ₜ := by
  rw [← copy_unit, copy_unit']

theorem unitors_equal : λₜ 𝟙_ₜ = ρₜ 𝟙_ₜ :=
  left_inv_eq_right_inv (f := λ⁻¹ₜ 𝟙_ₜ) (leftUnitor_comp_leftUnitorInv ..)
    (by rw [unitors_inv_equal, rightUnitorInv_comp_rightUnitor])

/-- Copying, then discarding both copies, is discarding. -/
@[simp] theorem discard_tensor_comp_copy (X : Objₜ) : εₜ (X ⊗ₒₜ X) ⊚ Δₜ X = εₜ X := by
  rw [discard_tensor, tensorHom_def' (f := εₜ X) (g := εₜ X)]
  simp only [comp_assoc]
  rw [comul_counit, ← rightUnitorInv_naturality, unitors_equal,
    rightUnitor_comp_rightUnitorInv_assoc]

/-- `X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z)`: exchanging the first two factors. -/
noncomputable def swapLeft (X Y Z : Objₜ) : Homₜ (X ⊗ₒₜ Y ⊗ₒₜ Z) (Y ⊗ₒₜ X ⊗ₒₜ Z) :=
  αₜ Y X Z ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Z) ⊚ α⁻¹ₜ X Y Z

theorem swapLeft_naturality (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ Z Z') :
    swapLeft X' Y' Z' ⊚ (f ⊗ₘₜ g ⊗ₘₜ h) = (g ⊗ₘₜ f ⊗ₘₜ h) ⊚ swapLeft X Y Z := by
  simp only [swapLeft]
  rw [comp_assoc, comp_assoc, associatorInv_naturality, tensorHom_comp_tensorHom_assoc,
    braiding_naturality, id_comp, ← associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
    comp_id]

/-- The middle-four interchange `(X ⊗ Y) ⊗ (X' ⊗ Y') ⟶ (X ⊗ X') ⊗ (Y ⊗ Y')` (Mathlib's
`tensorμ`). -/
noncomputable def tensorMu (X Y X' Y' : Objₜ) :
    Homₜ ((X ⊗ₒₜ Y) ⊗ₒₜ (X' ⊗ₒₜ Y')) ((X ⊗ₒₜ X') ⊗ₒₜ (Y ⊗ₒₜ Y')) :=
  α⁻¹ₜ X X' (Y ⊗ₒₜ Y') ⊚ (𝟙ₜ X ⊗ₘₜ swapLeft Y X' Y') ⊚ αₜ X Y (X' ⊗ₒₜ Y')

theorem tensorMu_naturality {P P' Q Q' R R' S S' : Objₜ} (f : Homₜ P P') (g : Homₜ Q Q')
    (h : Homₜ R R') (k : Homₜ S S') :
    tensorMu P' Q' R' S' ⊚ ((f ⊗ₘₜ g) ⊗ₘₜ (h ⊗ₘₜ k)) =
      ((f ⊗ₘₜ h) ⊗ₘₜ (g ⊗ₘₜ k)) ⊚ tensorMu P Q R S := by
  calc tensorMu P' Q' R' S' ⊚ ((f ⊗ₘₜ g) ⊗ₘₜ (h ⊗ₘₜ k))
      = α⁻¹ₜ P' R' (Q' ⊗ₒₜ S') ⊚ (f ⊗ₘₜ swapLeft Q' R' S' ⊚ (g ⊗ₘₜ h ⊗ₘₜ k)) ⊚
          αₜ P Q (R ⊗ₒₜ S) := by
        rw [tensorMu, comp_assoc, comp_assoc, associator_naturality,
          tensorHom_comp_tensorHom_assoc, id_comp]
    _ = α⁻¹ₜ P' R' (Q' ⊗ₒₜ S') ⊚ (f ⊗ₘₜ h ⊗ₘₜ g ⊗ₘₜ k) ⊚ (𝟙ₜ P ⊗ₘₜ swapLeft Q R S) ⊚
          αₜ P Q (R ⊗ₒₜ S) := by
        rw [swapLeft_naturality, tensorHom_comp_tensorHom_assoc, comp_id]
    _ = ((f ⊗ₘₜ h) ⊗ₘₜ (g ⊗ₘₜ k)) ⊚ tensorMu P Q R S := by
        rw [associatorInv_naturality_assoc, tensorMu]

/-- `copy_tensor` with the middle-four interchange (the form of Mathlib's `copy_tensor`). -/
theorem copy_tensor_eq_tensorMu (X Y : Objₜ) :
    Δₜ (X ⊗ₒₜ Y) = tensorMu X X Y Y ⊚ (Δₜ X ⊗ₘₜ Δₜ Y) := by
  rw [copy_tensor, tensorMu, swapLeft]
  simp only [comp_assoc]

/-- `f` is deterministic: it commutes with discarding and copying, a morphism of comonoids
(Mathlib's `Deterministic`, an abbreviation of `IsComonHom`). -/
structure Deterministic (f : Homₜ X Y) : Prop where
  discard_comp : εₜ Y ⊚ f = εₜ X
  copy_comp : Δₜ Y ⊚ f = (f ⊗ₘₜ f) ⊚ Δₜ X

theorem deterministic_id (X : Objₜ) : Deterministic (𝟙ₜ X) :=
  ⟨comp_id .., by rw [comp_id, id_tensorHom_id, id_comp]⟩

theorem Deterministic.comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : Deterministic f)
    (hg : Deterministic g) : Deterministic (g ⊚ f) :=
  ⟨by rw [← comp_assoc, hg.discard_comp, hf.discard_comp],
    by rw [← comp_assoc, hg.copy_comp, comp_assoc, hf.copy_comp, ← comp_assoc,
      tensorHom_comp_tensorHom]⟩

theorem Deterministic.tensorHom {f : Homₜ X X'} {g : Homₜ Y Y'} (hf : Deterministic f)
    (hg : Deterministic g) : Deterministic (f ⊗ₘₜ g) :=
  ⟨by rw [discard_tensor, discard_tensor, comp_assoc, tensorHom_comp_tensorHom, hf.discard_comp,
      hg.discard_comp],
    by rw [copy_tensor_eq_tensorMu, copy_tensor_eq_tensorMu, comp_assoc, tensorHom_comp_tensorHom,
      hf.copy_comp, hg.copy_comp, ← tensorHom_comp_tensorHom, ← comp_assoc (h := tensorMu ..),
      tensorMu_naturality, comp_assoc]⟩

/-- Discarding is deterministic. -/
theorem deterministic_discard (X : Objₜ) : Deterministic (εₜ X) :=
  ⟨by rw [discard_unit, id_comp], by
    rw [copy_unit', tensorHom_def' (f := εₜ X) (g := εₜ X), comp_assoc, comul_counit,
      rightUnitorInv_naturality]⟩

/-- The first marginal of `f : W ⟶ X ⊗ Y`: discard the second output. -/
noncomputable def marginalLeft (f : Homₜ W (X ⊗ₒₜ Y)) : Homₜ W X :=
  ρₜ X ⊚ (𝟙ₜ X ⊗ₘₜ εₜ Y) ⊚ f

/-- The second marginal of `f : W ⟶ X ⊗ Y`: discard the first output. -/
noncomputable def marginalRight (f : Homₜ W (X ⊗ₒₜ Y)) : Homₜ W Y :=
  λₜ Y ⊚ (εₜ X ⊗ₘₜ 𝟙ₜ Y) ⊚ f

theorem marginalLeft_comp (f : Homₜ W (X ⊗ₒₜ Y)) (g : Homₜ V W) :
    marginalLeft (f ⊚ g) = marginalLeft f ⊚ g := by
  simp only [marginalLeft, comp_assoc]

theorem marginalRight_comp (f : Homₜ W (X ⊗ₒₜ Y)) (g : Homₜ V W) :
    marginalRight (f ⊚ g) = marginalRight f ⊚ g := by
  simp only [marginalRight, comp_assoc]

@[simp] theorem marginalLeft_copy (X : Objₜ) : marginalLeft (Δₜ X) = 𝟙ₜ X := by
  rw [marginalLeft, comul_counit, rightUnitor_comp_rightUnitorInv]

@[simp] theorem marginalRight_copy (X : Objₜ) : marginalRight (Δₜ X) = 𝟙ₜ X := by
  rw [marginalRight, counit_comul, leftUnitor_comp_leftUnitorInv]

/-- The marginals of `(f ⊗ g) ⊚ h` in a copy-discard category: `g` is discarded after use. -/
theorem marginalLeft_tensorHom_comp' (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ W (X ⊗ₒₜ Y)) :
    marginalLeft ((f ⊗ₘₜ g) ⊚ h) = f ⊚ ρₜ X ⊚ (𝟙ₜ X ⊗ₘₜ (εₜ Y' ⊚ g)) ⊚ h := by
  simp only [marginalLeft]
  rw [tensorHom_comp_tensorHom_assoc, id_comp, tensorHom_def' (f := f) (g := εₜ Y' ⊚ g),
    comp_assoc, ← comp_assoc (h := ρₜ X'), rightUnitor_naturality, comp_assoc]

/-! ## Axioms: Markov -/

/-- Discarding is natural: discarding after any morphism is discarding (the morphisms are
normalized, like Markov kernels). -/
@[simp] theorem discard_natural {X Y : Objₜ} (f : Homₜ X Y) : εₜ Y ⊚ f = εₜ X :=
  MarkovCategory.discard_natural f

/-! ## Derived: Markov -/

@[simp] theorem discard_natural_assoc (f : Homₜ X Y) (h : Homₜ W X) :
    εₜ Y ⊚ f ⊚ h = εₜ X ⊚ h := by
  rw [← comp_assoc, discard_natural (f := f)]

/-- Every morphism to the unit object is discarding: the unit object is terminal (Mathlib's
`MarkovCategory.eq_discard`). -/
theorem eq_discard (f : Homₜ X 𝟙_ₜ) : f = εₜ X := by
  rw [← id_comp (f := f), ← discard_unit, discard_natural (f := f)]

theorem hom_unit_ext (f g : Homₜ X 𝟙_ₜ) : f = g := by
  rw [eq_discard f, eq_discard g]

/-- In a Markov category, a morphism is deterministic when it commutes with copying. -/
theorem deterministic_iff {f : Homₜ X Y} : Deterministic f ↔ Δₜ Y ⊚ f = (f ⊗ₘₜ f) ⊚ Δₜ X :=
  ⟨Deterministic.copy_comp, fun h => ⟨discard_natural (f := f), h⟩⟩

theorem marginalLeft_tensorHom_comp (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ W (X ⊗ₒₜ Y)) :
    marginalLeft ((f ⊗ₘₜ g) ⊚ h) = f ⊚ marginalLeft h := by
  rw [marginalLeft_tensorHom_comp', discard_natural (f := g), marginalLeft]

theorem marginalRight_tensorHom_comp (f : Homₜ X X') (g : Homₜ Y Y') (h : Homₜ W (X ⊗ₒₜ Y)) :
    marginalRight ((f ⊗ₘₜ g) ⊚ h) = g ⊚ marginalRight h := by
  simp only [marginalRight]
  rw [tensorHom_comp_tensorHom_assoc, id_comp, discard_natural (f := f),
    tensorHom_def (f := εₜ X) (g := g), comp_assoc, ← comp_assoc (h := λₜ Y'),
    leftUnitor_naturality, comp_assoc]

/-- The marginals of two morphisms run on copies of the input are the two morphisms. -/
@[simp] theorem marginalLeft_tensorHom_comp_copy (f : Homₜ W X) (g : Homₜ W Y) :
    marginalLeft ((f ⊗ₘₜ g) ⊚ Δₜ W) = f := by
  rw [marginalLeft_tensorHom_comp, marginalLeft_copy, comp_id]

@[simp] theorem marginalRight_tensorHom_comp_copy (f : Homₜ W X) (g : Homₜ W Y) :
    marginalRight ((f ⊗ₘₜ g) ⊚ Δₜ W) = g := by
  rw [marginalRight_tensorHom_comp, marginalRight_copy, comp_id]

end StructureTemplate.Examples.MarkovKernels

