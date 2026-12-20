import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# API template: closed structure (currying)

A category with a tensor product `⊗` and an internal hom `Y ⟹ Z`, an object standing for the
morphisms from `Y` to `Z`, with currying `X ⊗ Y ⟶ Z` into `X ⟶ (Y ⟹ Z)`, uncurrying, and
evaluation `(Y ⟹ Z) ⊗ Y ⟶ Z`: the laws of the adjunction `- ⊗ Y ⊣ Y ⟹ -` (currying and
uncurrying are inverse, uncurrying is natural in the source, evaluation is the uncurrying of the
identity) and the API they give: evaluation after currying, naturality in the target, the internal
hom as a functor in both arguments (`ihomMap`, `pre`), coevaluation, and Mathlib's `Adjunction`
between the functors `- ⊗ Y` and `Y ⟹ -`.

The template curries the first factor, `X ⊗ Y ⟶ Z` into `X ⟶ (Y ⟹ Z)`, as the families do
(`Function.curry`, `TensorProduct.curry`, `ContinuousMap.curry`). Mathlib's `MonoidalClosed`
curries the second (`curry : (A ⊗ Y ⟶ X) → (Y ⟶ A ⟶[C] X)`): the two agree up to the braiding of
a symmetric monoidal category.

Only the functoriality of the tensor product is needed, not its associator or unitors: the laws
are those of a right adjoint to each functor `- ⊗ Y`.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For linear maps
   (`Examples/LinearMapClosed.lean`): the objects are bundled modules (`ModuleCat ℚ`),
   `local notation "Homₜ" => LinearMap (RingHom.id ℚ)`,
   `local notation:80 g:81 " ⊚ " f:80 => LinearMap.comp g f`, and `⊗ₘₜ`, `curryₜ`, `uncurryₜ` are
   `TensorProduct.map`, `TensorProduct.curry` and `TensorProduct.lift`, restated as abbreviations
   whose types use the bundled objects. Declare the variables before the notations that name them:
   a local notation can name a section variable declared above it, not one declared below it.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The category and tensor product axioms come from the
   family's category API (templates `Category` and `Monoidal`). The derived proofs pass arguments
   to the axioms by name (`uncurry_natural_left (g := g) (h := h)`), so an extra explicit argument
   of the family's theorems does not break them.
4. **Rename** to the family's conventions (`lift` for `uncurry`, `lift_curry`). The derived proofs
   use only the axioms, so they compile with few changes.
5. **Check** with `#lint`: the `simp` attributes here may not suit the family's simp set.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects and morphisms live in `Type` here; use the family's universes (`Type u`,
  `Sort u`, several of them).
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object)
  or to single statements: continuous maps uncurry only from a locally compact `Y`
  (`ContinuousMap.uncurry` needs `[LocallyCompactSpace Y]`), so the axioms that uncurry carry that
  hypothesis on `Y`, and the derived statements that use them inherit it.
* **Bundled objects.** When the objects are bundled (`ModuleCat R`, `TopCat`) and the family's
  operations are stated on the underlying types (`TensorProduct.map f g : ↑X ⊗[R] ↑Y →ₗ[R] _`),
  restate them as abbreviations typed with the bundled objects: otherwise the morphisms built by
  the derived proofs have types that `rw` with the laws does not match. A notation that names a
  section variable (a ring `R`) cannot type a `variable` command (the template's
  `variable {W X Y Z … : Objₜ}`): such a variable elaborates to `sorry`, with only a warning.
  Bind the objects in each statement, or fix the parameter.
* **No evaluation.** A family with no named evaluation drops `evₜ` and `uncurry_id_eq_ev`, and
  takes `uncurryₜ (𝟙ₜ (Y ⟹ₜ Z))` for it.
* **Currying the second factor.** For a family that curries `A ⊗ X ⟶ Z` into `X ⟶ (A ⟹ Z)`, as
  Mathlib's `MonoidalClosed` does, swap the factors in every tensor product of the file.
* **Cartesian families.** When the tensor product is a product, the family is cartesian closed
  (Mathlib's `CartesianClosed`), and evaluation and currying are `fun p => p.1 p.2` and
  `Function.curry` on the underlying functions.
* **More structure.** With the associator and unitors of the template `Monoidal`, the internal
  composition `(Y ⟹ Z) ⊗ (X ⟹ Y) ⟶ X ⟹ Z` and the isomorphism `(𝟙_ ⟹ X) ≅ X` follow; with
  its braiding, Mathlib's `MonoidalClosed`. They are not part of this file.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.

## Mathlib cases

`MonoidalClosed` (`Mathlib.CategoryTheory.Monoidal.Closed.Basic`, with `curry`, `uncurry`,
`ihom.ev`, `ihom.coev`, `pre`) and `CartesianClosed` (`Mathlib.CategoryTheory.Closed.Cartesian`)
are the structures; their instances include types, `ModuleCat R` and presheaf categories.
Families: linear maps (`TensorProduct.curry`, `TensorProduct.lift`, `TensorProduct.uncurry`,
`LinearMap.flip`; instantiated in `Examples/LinearMapClosed.lean`), continuous maps with the
compact-open topology (`ContinuousMap.curry`, `ContinuousMap.uncurry`, evaluation continuous by
`ContinuousEval`), functions (`Function.curry`, `Function.uncurry`).
-/

namespace StructureTemplate.Closed

open CategoryTheory

/-! ## Signature -/

/-- The objects. -/
axiom TObj : Type
/-- The morphisms from `X` to `Y`. -/
axiom THom : TObj → TObj → Type
/-- Composition: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `X`. -/
axiom tid (X : TObj) : THom X X
/-- The tensor product of two objects. -/
axiom TTensor : TObj → TObj → TObj
/-- The tensor product of two morphisms. -/
axiom ttensorHom {X X' Y Y' : TObj} : THom X X' → THom Y Y' → THom (TTensor X Y) (TTensor X' Y')
/-- The internal hom: the object of morphisms from `Y` to `Z`. -/
axiom TIHom : TObj → TObj → TObj
/-- Currying `X ⊗ Y ⟶ Z` into `X ⟶ (Y ⟹ Z)`. -/
axiom tcurry {X Y Z : TObj} : THom (TTensor X Y) Z → THom X (TIHom Y Z)
/-- Uncurrying `X ⟶ (Y ⟹ Z)` into `X ⊗ Y ⟶ Z`. -/
axiom tuncurry {X Y Z : TObj} : THom X (TIHom Y Z) → THom (TTensor X Y) Z
/-- Evaluation `(Y ⟹ Z) ⊗ Y ⟶ Z`. -/
axiom tev (Y Z : TObj) : THom (TTensor (TIHom Y Z) Y) Z

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local infixr:70 " ⊗ₒₜ " => TTensor
local infixr:70 " ⊗ₘₜ " => ttensorHom
local infixr:60 " ⟹ₜ " => TIHom
local notation "curryₜ" => tcurry
local notation "uncurryₜ" => tuncurry
local notation "evₜ" => tev

/-! ## Axioms: category -/

axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Axioms: tensor product -/

/-- The tensor product of two identities is an identity. -/
@[simp] axiom id_tensorHom_id (X Y : Objₜ) : 𝟙ₜ X ⊗ₘₜ 𝟙ₜ Y = 𝟙ₜ (X ⊗ₒₜ Y)

/-- The tensor product of morphisms commutes with composition (interchange law). -/
@[simp] axiom tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Objₜ} (g₁ : Homₜ Y₁ Z₁)
    (g₂ : Homₜ Y₂ Z₂) (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) :
    (g₁ ⊗ₘₜ g₂) ⊚ (f₁ ⊗ₘₜ f₂) = (g₁ ⊚ f₁) ⊗ₘₜ (g₂ ⊚ f₂)

/-! ## Axioms: closed -/

@[simp] axiom uncurry_curry {X Y Z : Objₜ} (f : Homₜ (X ⊗ₒₜ Y) Z) : uncurryₜ (curryₜ f) = f

@[simp] axiom curry_uncurry {X Y Z : Objₜ} (g : Homₜ X (Y ⟹ₜ Z)) : curryₜ (uncurryₜ g) = g

/-- Uncurrying is natural in the source. -/
axiom uncurry_natural_left {W X Y Z : Objₜ} (g : Homₜ X (Y ⟹ₜ Z)) (h : Homₜ W X) :
    uncurryₜ (g ⊚ h) = uncurryₜ g ⊚ (h ⊗ₘₜ 𝟙ₜ Y)

/-- Evaluation is the uncurrying of the identity. -/
axiom uncurry_id_eq_ev (Y Z : Objₜ) : uncurryₜ (𝟙ₜ (Y ⟹ₜ Z)) = evₜ Y Z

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

end StructureTemplate.Closed
