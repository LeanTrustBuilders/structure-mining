import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Ring.Rat
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Example: the closed template instantiated for linear maps

Generated from `StructureTemplates/Closed.lean`: the objects are `ℚ`-vector spaces (bundled as
`ModuleCat ℚ`), the morphisms are linear maps (not `ModuleCat`'s morphisms, which wrap them), the
tensor product is `TensorProduct` with `TensorProduct.map`, the internal hom `Y ⟹ₜ Z` is the space
`Y →ₗ[ℚ] Z`, currying is `TensorProduct.curry`, uncurrying `TensorProduct.lift`, and evaluation the
uncurrying of the identity; the axioms are theorems proved by evaluating on pure tensors, and every
other line is the template's, unchanged.

The signature's axioms become abbreviations of Mathlib's definitions, with the same names: a
notation cannot fix a universe, and Mathlib states the types of `TensorProduct.map`, `curry` and
`lift` with the underlying types (`↑X ⊗[ℚ] ↑Y`), not the bundled objects (`↑(ModuleCat.of ℚ _)`),
so that `rw` with the template's laws would not match. Nothing in the proofs uses `ℚ` beyond its
being a commutative ring. A general ring `R` would be a section variable named by the notations,
and a `variable` command whose type goes through such a notation (the template's
`variable {W X Y Z … : Objₜ}`) elaborates silently to `sorry`.
-/

namespace StructureTemplate.Examples.LinearMapClosed

open CategoryTheory

/-! ## Signature -/

/-- The objects: `ℚ`-vector spaces in `Type`. -/
abbrev TObj : Type 1 := ModuleCat.{0} ℚ

/-- The tensor product of two objects. -/
abbrev TTensor (X Y : TObj) : TObj := ModuleCat.of ℚ (TensorProduct ℚ X Y)

/-- The internal hom: the space of linear maps. -/
abbrev TIHom (Y Z : TObj) : TObj := ModuleCat.of ℚ (Y →ₗ[ℚ] Z)

/-- `TensorProduct.map`, between the bundled objects. -/
abbrev ttensorHom {X X' Y Y' : TObj} (f : X →ₗ[ℚ] X') (g : Y →ₗ[ℚ] Y') :
    TTensor X Y →ₗ[ℚ] TTensor X' Y' :=
  TensorProduct.map f g

/-- `TensorProduct.curry`, between the bundled objects. -/
abbrev tcurry {X Y Z : TObj} (f : TTensor X Y →ₗ[ℚ] Z) : X →ₗ[ℚ] TIHom Y Z :=
  TensorProduct.curry f

/-- `TensorProduct.lift`, between the bundled objects. -/
abbrev tuncurry {X Y Z : TObj} (g : X →ₗ[ℚ] TIHom Y Z) : TTensor X Y →ₗ[ℚ] Z :=
  TensorProduct.lift g

/-- Evaluation, the uncurrying of the identity. -/
abbrev tev (Y Z : TObj) : TTensor (TIHom Y Z) Y →ₗ[ℚ] Z :=
  TensorProduct.lift LinearMap.id

local notation "Objₜ" => TObj
local notation "Homₜ" => LinearMap (RingHom.id ℚ)
local notation:80 g:81 " ⊚ " f:80 => LinearMap.comp g f
local notation "𝟙ₜ " X:max => (LinearMap.id : LinearMap (RingHom.id ℚ) X X)
local infixr:70 " ⊗ₒₜ " => TTensor
local infixr:70 " ⊗ₘₜ " => ttensorHom
local infixr:60 " ⟹ₜ " => TIHom
local notation "curryₜ" => tcurry
local notation "uncurryₜ" => tuncurry
local notation "evₜ" => tev

/-! ## Axioms: category -/

theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  LinearMap.comp_assoc f g h

@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  LinearMap.id_comp f

@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  LinearMap.comp_id f

/-! ## Axioms: tensor product -/

/-- The tensor product of two identities is an identity. -/
@[simp] theorem id_tensorHom_id (X Y : Objₜ) : 𝟙ₜ X ⊗ₘₜ 𝟙ₜ Y = 𝟙ₜ (X ⊗ₒₜ Y) :=
  TensorProduct.map_id

/-- The tensor product of morphisms commutes with composition (interchange law). -/
@[simp] theorem tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Objₜ} (g₁ : Homₜ Y₁ Z₁)
    (g₂ : Homₜ Y₂ Z₂) (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) :
    (g₁ ⊗ₘₜ g₂) ⊚ (f₁ ⊗ₘₜ f₂) = (g₁ ⊚ f₁) ⊗ₘₜ (g₂ ⊚ f₂) :=
  (TensorProduct.map_comp g₁ g₂ f₁ f₂).symm

/-! ## Axioms: closed -/

@[simp] theorem uncurry_curry {X Y Z : Objₜ} (f : Homₜ (X ⊗ₒₜ Y) Z) : uncurryₜ (curryₜ f) = f :=
  TensorProduct.ext' fun _ _ => rfl

@[simp] theorem curry_uncurry {X Y Z : Objₜ} (g : Homₜ X (Y ⟹ₜ Z)) : curryₜ (uncurryₜ g) = g :=
  LinearMap.ext₂ fun _ _ => rfl

/-- Uncurrying is natural in the source. -/
theorem uncurry_natural_left {W X Y Z : Objₜ} (g : Homₜ X (Y ⟹ₜ Z)) (h : Homₜ W X) :
    uncurryₜ (g ⊚ h) = uncurryₜ g ⊚ (h ⊗ₘₜ 𝟙ₜ Y) :=
  TensorProduct.ext' fun _ _ => rfl

/-- Evaluation is the uncurrying of the identity. -/
theorem uncurry_id_eq_ev (Y Z : Objₜ) : uncurryₜ (𝟙ₜ (Y ⟹ₜ Z)) = evₜ Y Z :=
  rfl

variable {W X Y Z X' Y' Z' Z'' : Objₜ}

/-! ## Derived: category -/

/-- The category whose morphisms are the family's (`f ≫ g` is `g ⊚ f`). A definition, not an
instance: the objects may carry other categories. -/
@[instance_reducible] noncomputable def toCategory : Category Objₜ where
  Hom X Y := Homₜ X Y
  id X := 𝟙ₜ X
  comp f g := g ⊚ f
  id_comp f := comp_id (f := f)
  comp_id f := id_comp (f := f)
  assoc f g h := (comp_assoc (h := h) (g := g) (f := f)).symm

/-! ## Derived: tensor product -/

/-- The two factors of a tensor product act independently (Mathlib's `whisker_exchange`). -/
theorem whisker_exchange (f : Homₜ X X') (g : Homₜ Y Y') :
    (𝟙ₜ X' ⊗ₘₜ g) ⊚ (f ⊗ₘₜ 𝟙ₜ Y) = (f ⊗ₘₜ 𝟙ₜ Y') ⊚ (𝟙ₜ X ⊗ₘₜ g) := by
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, id_comp, comp_id, id_comp, comp_id]

/-! ## Derived: closed -/

@[simp] theorem curry_inj {f g : Homₜ (X ⊗ₒₜ Y) Z} : curryₜ f = curryₜ g ↔ f = g :=
  ⟨fun h => by rw [← uncurry_curry (f := f), h, uncurry_curry], fun h => by rw [h]⟩

@[simp] theorem uncurry_inj {f g : Homₜ X (Y ⟹ₜ Z)} : uncurryₜ f = uncurryₜ g ↔ f = g :=
  ⟨fun h => by rw [← curry_uncurry (g := f), h, curry_uncurry], fun h => by rw [h]⟩

theorem curry_injective : Function.Injective fun f : Homₜ (X ⊗ₒₜ Y) Z => curryₜ f :=
  fun _ _ h => curry_inj.1 h

theorem uncurry_injective : Function.Injective fun g : Homₜ X (Y ⟹ₜ Z) => uncurryₜ g :=
  fun _ _ h => uncurry_inj.1 h

theorem curry_eq_iff {f : Homₜ (X ⊗ₒₜ Y) Z} {g : Homₜ X (Y ⟹ₜ Z)} :
    curryₜ f = g ↔ f = uncurryₜ g := by
  constructor
  · rintro rfl
    rw [uncurry_curry]
  · rintro rfl
    rw [curry_uncurry]

theorem eq_curry_iff {f : Homₜ (X ⊗ₒₜ Y) Z} {g : Homₜ X (Y ⟹ₜ Z)} :
    g = curryₜ f ↔ uncurryₜ g = f := by
  rw [eq_comm, curry_eq_iff, eq_comm]

/-- Uncurrying is evaluation after `g ⊗ 𝟙` (Mathlib's `uncurry_eq`). -/
theorem uncurry_eq (g : Homₜ X (Y ⟹ₜ Z)) : uncurryₜ g = evₜ Y Z ⊚ (g ⊗ₘₜ 𝟙ₜ Y) := by
  have h := uncurry_natural_left (g := 𝟙ₜ (Y ⟹ₜ Z)) (h := g)
  rwa [id_comp, uncurry_id_eq_ev] at h

/-- Evaluation undoes currying. -/
@[simp] theorem ev_comp_curry (f : Homₜ (X ⊗ₒₜ Y) Z) :
    evₜ Y Z ⊚ (curryₜ f ⊗ₘₜ 𝟙ₜ Y) = f := by
  rw [← uncurry_eq, uncurry_curry]

@[simp] theorem curry_ev (Y Z : Objₜ) : curryₜ (evₜ Y Z) = 𝟙ₜ (Y ⟹ₜ Z) := by
  rw [← uncurry_id_eq_ev, curry_uncurry]

/-- Currying is natural in the source (Mathlib's `curry_natural_left`). -/
theorem curry_natural_left (f : Homₜ (X ⊗ₒₜ Y) Z) (h : Homₜ W X) :
    curryₜ (f ⊚ (h ⊗ₘₜ 𝟙ₜ Y)) = curryₜ f ⊚ h := by
  calc curryₜ (f ⊚ (h ⊗ₘₜ 𝟙ₜ Y)) = curryₜ (uncurryₜ (curryₜ f) ⊚ (h ⊗ₘₜ 𝟙ₜ Y)) := by
        rw [uncurry_curry]
    _ = curryₜ f ⊚ h := by
        rw [← uncurry_natural_left (g := curryₜ f) (h := h), curry_uncurry]

/-- The internal hom on morphisms: `Y ⟹ Z ⟶ Y ⟹ Z'`, composing with `h` (Mathlib's
`(ihom Y).map h`). -/
noncomputable def ihomMap (Y : Objₜ) (h : Homₜ Z Z') : Homₜ (Y ⟹ₜ Z) (Y ⟹ₜ Z') :=
  curryₜ (h ⊚ evₜ Y Z)

@[simp] theorem uncurry_ihomMap (Y : Objₜ) (h : Homₜ Z Z') :
    uncurryₜ (ihomMap Y h) = h ⊚ evₜ Y Z := by
  rw [ihomMap, uncurry_curry]

/-- Currying is natural in the target (Mathlib's `curry_natural_right`). -/
theorem curry_natural_right (f : Homₜ (X ⊗ₒₜ Y) Z) (h : Homₜ Z Z') :
    curryₜ (h ⊚ f) = ihomMap Y h ⊚ curryₜ f := by
  rw [ihomMap, ← curry_natural_left, comp_assoc, ev_comp_curry]

/-- Uncurrying is natural in the target (Mathlib's `uncurry_natural_right`). -/
theorem uncurry_natural_right (g : Homₜ X (Y ⟹ₜ Z)) (h : Homₜ Z Z') :
    uncurryₜ (ihomMap Y h ⊚ g) = h ⊚ uncurryₜ g := by
  apply curry_inj.1
  rw [curry_uncurry, curry_natural_right, curry_uncurry]

@[simp] theorem ihomMap_id (Y Z : Objₜ) : ihomMap Y (𝟙ₜ Z) = 𝟙ₜ (Y ⟹ₜ Z) := by
  rw [ihomMap, id_comp, curry_ev]

theorem ihomMap_comp (Y : Objₜ) (k : Homₜ Z' Z'') (h : Homₜ Z Z') :
    ihomMap Y (k ⊚ h) = ihomMap Y k ⊚ ihomMap Y h := by
  change curryₜ ((k ⊚ h) ⊚ evₜ Y Z) = ihomMap Y k ⊚ curryₜ (h ⊚ evₜ Y Z)
  rw [comp_assoc, curry_natural_right (f := h ⊚ evₜ Y Z) (h := k)]

/-- Evaluation is natural in the target (Mathlib's `ihom.ev_naturality`). -/
theorem ev_naturality (Y : Objₜ) (h : Homₜ Z Z') :
    evₜ Y Z' ⊚ (ihomMap Y h ⊗ₘₜ 𝟙ₜ Y) = h ⊚ evₜ Y Z := by
  rw [← uncurry_eq, uncurry_ihomMap]

/-- The coevaluation `X ⟶ Y ⟹ (X ⊗ Y)`, the currying of the identity (Mathlib's `ihom.coev`). -/
noncomputable def coev (X Y : Objₜ) : Homₜ X (Y ⟹ₜ (X ⊗ₒₜ Y)) :=
  curryₜ (𝟙ₜ (X ⊗ₒₜ Y))

@[simp] theorem uncurry_coev (X Y : Objₜ) : uncurryₜ (coev X Y) = 𝟙ₜ (X ⊗ₒₜ Y) := by
  rw [coev, uncurry_curry]

/-- Evaluation after coevaluation is the identity (a triangle identity, Mathlib's
`ihom.ev_coev`). -/
@[simp] theorem ev_comp_coev (X Y : Objₜ) :
    evₜ Y (X ⊗ₒₜ Y) ⊚ (coev X Y ⊗ₘₜ 𝟙ₜ Y) = 𝟙ₜ (X ⊗ₒₜ Y) := by
  rw [coev, ev_comp_curry]

/-- Currying is coevaluation followed by the internal hom of `f` (Mathlib's `curry_eq`). -/
theorem curry_eq (f : Homₜ (X ⊗ₒₜ Y) Z) : curryₜ f = ihomMap Y f ⊚ coev X Y := by
  rw [coev, ← curry_natural_right, comp_id]

/-- The internal hom on the first argument: `Y' ⟹ Z ⟶ Y ⟹ Z`, precomposing with `f : Y ⟶ Y'`
(Mathlib's `MonoidalClosed.pre`). -/
noncomputable def pre (f : Homₜ Y Y') (Z : Objₜ) : Homₜ (Y' ⟹ₜ Z) (Y ⟹ₜ Z) :=
  curryₜ (evₜ Y' Z ⊚ (𝟙ₜ (Y' ⟹ₜ Z) ⊗ₘₜ f))

@[simp] theorem uncurry_pre (f : Homₜ Y Y') (Z : Objₜ) :
    uncurryₜ (pre f Z) = evₜ Y' Z ⊚ (𝟙ₜ (Y' ⟹ₜ Z) ⊗ₘₜ f) := by
  rw [pre, uncurry_curry]

@[simp] theorem pre_id (Y Z : Objₜ) : pre (𝟙ₜ Y) Z = 𝟙ₜ (Y ⟹ₜ Z) := by
  rw [pre, id_tensorHom_id, comp_id, curry_ev]

/-- Precomposition is contravariant in the morphism. -/
theorem pre_comp (g : Homₜ Y' Z') (f : Homₜ Y Y') (Z : Objₜ) :
    pre (g ⊚ f) Z = pre f Z ⊚ pre g Z := by
  apply uncurry_inj.1
  rw [uncurry_natural_left (g := pre f Z) (h := pre g Z), uncurry_pre (f := g ⊚ f),
    uncurry_pre (f := f), comp_assoc (h := evₜ Y' Z), whisker_exchange,
    ← comp_assoc (h := evₜ Y' Z), ← uncurry_eq, uncurry_pre (f := g), comp_assoc,
    tensorHom_comp_tensorHom, id_comp]

/-- The internal hom is a bifunctor: `pre` commutes with `ihomMap`. -/
theorem pre_comp_ihomMap (f : Homₜ Y Y') (h : Homₜ Z Z') :
    pre f Z' ⊚ ihomMap Y' h = ihomMap Y h ⊚ pre f Z := by
  apply uncurry_inj.1
  rw [uncurry_natural_left (g := pre f Z') (h := ihomMap Y' h), uncurry_pre (f := f) (Z := Z'),
    uncurry_natural_right (g := pre f Z) (h := h), uncurry_pre (f := f) (Z := Z),
    comp_assoc (h := evₜ Y' Z'), whisker_exchange, ← comp_assoc (h := evₜ Y' Z'), ← uncurry_eq,
    uncurry_ihomMap, comp_assoc]

section

attribute [local instance] toCategory

/-- The functor `- ⊗ Y`. -/
@[simps] noncomputable def tensorRightFunctor (Y : Objₜ) : Objₜ ⥤ Objₜ where
  obj X := X ⊗ₒₜ Y
  map h := h ⊗ₘₜ 𝟙ₜ Y
  map_id X := id_tensorHom_id (X := X) (Y := Y)
  map_comp f g := by
    change (g ⊚ f) ⊗ₘₜ 𝟙ₜ Y = (g ⊗ₘₜ 𝟙ₜ Y) ⊚ (f ⊗ₘₜ 𝟙ₜ Y)
    rw [tensorHom_comp_tensorHom, id_comp]

/-- The internal hom `Y ⟹ -` as a functor (Mathlib's `ihom Y`). -/
@[simps] noncomputable def ihomFunctor (Y : Objₜ) : Objₜ ⥤ Objₜ where
  obj Z := Y ⟹ₜ Z
  map h := ihomMap Y h
  map_id Z := ihomMap_id (Y := Y) (Z := Z)
  map_comp f g := ihomMap_comp (Y := Y) (k := g) (h := f)

/-- Currying is an adjunction `- ⊗ Y ⊣ Y ⟹ -` (Mathlib's `ihom.adjunction`, with the factors in
the order of the family). A definition on the category `toCategory`. -/
noncomputable def toAdjunction (Y : Objₜ) : tensorRightFunctor Y ⊣ ihomFunctor Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun := curryₜ
          invFun := uncurryₜ
          left_inv f := uncurry_curry (f := f)
          right_inv g := curry_uncurry (g := g) }
      homEquiv_naturality_left_symm f g := uncurry_natural_left (g := g) (h := f)
      homEquiv_naturality_right f g := curry_natural_right (f := f) (h := g) }

end

end StructureTemplate.Examples.LinearMapClosed
