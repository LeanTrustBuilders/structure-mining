import Mathlib.CategoryTheory.MarkovCategory.Basic

/-!
# API template: copy-discard and Markov categories

A symmetric monoidal category in which every object has a copy `Δ : X ⟶ X ⊗ X` and a discard
`ε : X ⟶ 𝟙_` forming a commutative comonoid, compatibly with the tensor product: the laws of a
copy-discard category (Cho–Jacobs, Fritz) and the API they give: deterministic morphisms (those
that commute with copying and discarding, closed under composition and tensor product), the
marginals of a morphism into a tensor product, the middle-four interchange, and Mathlib's
`CopyDiscardCategory`; with an optional Markov block (discarding is natural: the morphisms are
normalized, like Markov kernels), where the unit object is terminal, a morphism is deterministic
when it commutes with copying, the marginals of `(f ⊗ g) ⊚ Δ` are `f` and `g`, and the structure is
Mathlib's `MarkovCategory`.

The symmetric monoidal structure is restated from the template `Monoidal`: its signature, its
axioms, and the part of its API used here, with the same names and statements. A family
instantiates that template first and takes these blocks from it. As there, each structural
isomorphism is a pair of morphisms with the two inverse laws.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For s-finite kernels
   bundled as Mathlib's `SFinKer`: `local notation "Homₜ" => SFinKer.Hom`, `⊚` the composition
   `∘ₖ` of the underlying kernels, `local infixr:70 " ⊗ₘₜ " => …` the parallel composition `∥ₖ`,
   the structural maps deterministic kernels (`Kernel.deterministic MeasurableEquiv.prodAssoc _`,
   `Kernel.swap`), `Δₜ X` and `εₜ X` from `ProbabilityTheory.Kernel.copy` and
   `ProbabilityTheory.Kernel.discard`. Declare the variables before the notations that name them:
   a local notation can name a section variable declared above it, not one declared below it.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The category, monoidal and symmetric axioms come from
   the family's instance of the template `Monoidal`. The derived proofs pass arguments to the
   axioms by name (`discard_natural (f := g)`), so an extra explicit argument of the family's
   theorems does not break them. Drop the Markov block for a family whose morphisms are not
   normalized (s-finite kernels, measures as morphisms from the unit).
4. **Rename** to the family's conventions (`swap_copy` for `comul_comm`, `discard_comp` for
   `discard_natural` with kernels). The derived proofs use only the axioms, so they compile with
   few changes.
5. **Check** with `#lint`: the `simp` attributes here may not suit the family's simp set.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects and morphisms live in `Type` here; use the family's universes (`Type u`,
  `Sort u`, several of them).
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object,
  such as `[MeasurableSpace α]`) or to single statements: for unbundled kernels, s-finiteness
  (`[IsSFiniteKernel κ]`) in `tensorHom_comp_tensorHom` and what uses it, and Markov kernels
  (`[IsMarkovKernel κ]`) in `discard_natural`.
* **Redundant laws.** `copy_unit`, a field of Mathlib's class, follows from `counit_comul` and
  `discard_unit`, and is derived here. Conversely `comul_counit` follows from `counit_comul`,
  `comul_comm` and the braiding on the unit (`braiding_rightUnitor` in `Monoidal`); it stays an
  axiom, as in Mathlib, so that this file does not restate Kelly's coherence lemmas.
* **Cartesian families.** When the tensor product is a product (functions, continuous maps), copy
  is the diagonal and discard the map to the point: every morphism is deterministic and the
  family is Markov. The template `Products` gives this structure directly.
* **Deterministic morphisms.** `Deterministic` is a structure with the two laws of a comonoid
  morphism, like Mathlib's `IsComonHom`; in a Markov category the first is automatic
  (`deterministic_iff`). Copying, the structural isomorphisms, and (in Mathlib's
  `PositiveCategory`) every isomorphism are deterministic too, but their proofs need more
  coherence than this file restates.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.

## Mathlib cases

`CopyDiscardCategory` (`Mathlib.CategoryTheory.CopyDiscardCategory.Basic`), `MarkovCategory`
(`Mathlib.CategoryTheory.MarkovCategory.Basic`) and `Deterministic`
(`Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic`) are the structures; their instances
are s-finite kernels (`SFinKer`, copy-discard) and Markov kernels (`Stoch`, a positive Markov
category) in `Mathlib.Probability.Kernel.Category`, and every cartesian monoidal category
(`Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian`). The class is instantiated in
`Examples/MathlibMarkov.lean`. Families: kernels with `Kernel.copy`, `Kernel.discard` and `∥ₖ`
(`Kernel.swap_copy`, `Kernel.parallelComp_comp_copy`, `Kernel.discard_comp`,
`Kernel.parallelComp_self_comp_copy` for deterministic kernels).
-/

namespace StructureTemplate.CopyDiscard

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
/-- The unit object. -/
axiom TUnit : TObj
/-- The associator `(X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)`. -/
axiom tassociator (X Y Z : TObj) : THom (TTensor (TTensor X Y) Z) (TTensor X (TTensor Y Z))
/-- The inverse of the associator. -/
axiom tassociatorInv (X Y Z : TObj) : THom (TTensor X (TTensor Y Z)) (TTensor (TTensor X Y) Z)
/-- The left unitor `𝟙_ ⊗ X ⟶ X`. -/
axiom tleftUnitor (X : TObj) : THom (TTensor TUnit X) X
/-- The inverse of the left unitor. -/
axiom tleftUnitorInv (X : TObj) : THom X (TTensor TUnit X)
/-- The right unitor `X ⊗ 𝟙_ ⟶ X`. -/
axiom trightUnitor (X : TObj) : THom (TTensor X TUnit) X
/-- The inverse of the right unitor. -/
axiom trightUnitorInv (X : TObj) : THom X (TTensor X TUnit)

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local infixr:70 " ⊗ₒₜ " => TTensor
local infixr:70 " ⊗ₘₜ " => ttensorHom
local notation "𝟙_ₜ" => TUnit
local notation "αₜ" => tassociator
local notation "α⁻¹ₜ" => tassociatorInv
local notation "λₜ" => tleftUnitor
local notation "λ⁻¹ₜ" => tleftUnitorInv
local notation "ρₜ" => trightUnitor
local notation "ρ⁻¹ₜ" => trightUnitorInv

/-! ## Axioms: category -/

axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Axioms: monoidal -/

/-- The tensor product of two identities is an identity. -/
@[simp] axiom id_tensorHom_id (X Y : Objₜ) : 𝟙ₜ X ⊗ₘₜ 𝟙ₜ Y = 𝟙ₜ (X ⊗ₒₜ Y)

/-- The tensor product of morphisms commutes with composition (interchange law). -/
@[simp] axiom tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Objₜ} (g₁ : Homₜ Y₁ Z₁)
    (g₂ : Homₜ Y₂ Z₂) (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂) :
    (g₁ ⊗ₘₜ g₂) ⊚ (f₁ ⊗ₘₜ f₂) = (g₁ ⊚ f₁) ⊗ₘₜ (g₂ ⊚ f₂)

@[simp] axiom associatorInv_comp_associator (X Y Z : Objₜ) :
    α⁻¹ₜ X Y Z ⊚ αₜ X Y Z = 𝟙ₜ ((X ⊗ₒₜ Y) ⊗ₒₜ Z)

@[simp] axiom associator_comp_associatorInv (X Y Z : Objₜ) :
    αₜ X Y Z ⊚ α⁻¹ₜ X Y Z = 𝟙ₜ (X ⊗ₒₜ Y ⊗ₒₜ Z)

@[simp] axiom leftUnitorInv_comp_leftUnitor (X : Objₜ) : λ⁻¹ₜ X ⊚ λₜ X = 𝟙ₜ (𝟙_ₜ ⊗ₒₜ X)

@[simp] axiom leftUnitor_comp_leftUnitorInv (X : Objₜ) : λₜ X ⊚ λ⁻¹ₜ X = 𝟙ₜ X

@[simp] axiom rightUnitorInv_comp_rightUnitor (X : Objₜ) : ρ⁻¹ₜ X ⊚ ρₜ X = 𝟙ₜ (X ⊗ₒₜ 𝟙_ₜ)

@[simp] axiom rightUnitor_comp_rightUnitorInv (X : Objₜ) : ρₜ X ⊚ ρ⁻¹ₜ X = 𝟙ₜ X

/-- The associator is natural. -/
axiom associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Objₜ} (f₁ : Homₜ X₁ Y₁) (f₂ : Homₜ X₂ Y₂)
    (f₃ : Homₜ X₃ Y₃) :
    αₜ Y₁ Y₂ Y₃ ⊚ ((f₁ ⊗ₘₜ f₂) ⊗ₘₜ f₃) = (f₁ ⊗ₘₜ f₂ ⊗ₘₜ f₃) ⊚ αₜ X₁ X₂ X₃

/-- The left unitor is natural. -/
axiom leftUnitor_naturality {X Y : Objₜ} (f : Homₜ X Y) : λₜ Y ⊚ (𝟙ₜ 𝟙_ₜ ⊗ₘₜ f) = f ⊚ λₜ X

/-- The right unitor is natural. -/
axiom rightUnitor_naturality {X Y : Objₜ} (f : Homₜ X Y) : ρₜ Y ⊚ (f ⊗ₘₜ 𝟙ₜ 𝟙_ₜ) = f ⊚ ρₜ X

/-- The pentagon: the two ways from `((W ⊗ X) ⊗ Y) ⊗ Z` to `W ⊗ (X ⊗ (Y ⊗ Z))` agree. -/
@[simp] axiom pentagon (W X Y Z : Objₜ) :
    (𝟙ₜ W ⊗ₘₜ αₜ X Y Z) ⊚ αₜ W (X ⊗ₒₜ Y) Z ⊚ (αₜ W X Y ⊗ₘₜ 𝟙ₜ Z) =
      αₜ W X (Y ⊗ₒₜ Z) ⊚ αₜ (W ⊗ₒₜ X) Y Z

/-- The triangle: the two ways from `(X ⊗ 𝟙_) ⊗ Y` to `X ⊗ Y` agree. -/
@[simp] axiom triangle (X Y : Objₜ) : (𝟙ₜ X ⊗ₘₜ λₜ Y) ⊚ αₜ X 𝟙_ₜ Y = ρₜ X ⊗ₘₜ 𝟙ₜ Y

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

/-- The braiding `X ⊗ Y ⟶ Y ⊗ X`. -/
axiom tbraiding (X Y : Objₜ) : Homₜ (X ⊗ₒₜ Y) (Y ⊗ₒₜ X)

local notation "βₜ" => tbraiding

/-! ## Axioms: symmetric -/

/-- The braiding is natural. -/
axiom braiding_naturality {X X' Y Y' : Objₜ} (f : Homₜ X X') (g : Homₜ Y Y') :
    βₜ X' Y' ⊚ (f ⊗ₘₜ g) = (g ⊗ₘₜ f) ⊚ βₜ X Y

/-- The hexagon: braiding `X` past `Y ⊗ Z` is braiding it past `Y`, then past `Z`. -/
axiom hexagon_forward (X Y Z : Objₜ) :
    αₜ Y Z X ⊚ βₜ X (Y ⊗ₒₜ Z) ⊚ αₜ X Y Z =
      (𝟙ₜ Y ⊗ₘₜ βₜ X Z) ⊚ αₜ Y X Z ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Z)

/-- The braiding is its own inverse. -/
@[simp] axiom symmetry (X Y : Objₜ) : βₜ Y X ⊚ βₜ X Y = 𝟙ₜ (X ⊗ₒₜ Y)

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

/-! ## Signature: copy-discard -/

/-- Copying `X ⟶ X ⊗ X`. -/
axiom tcopy (X : Objₜ) : Homₜ X (X ⊗ₒₜ X)
/-- Discarding `X ⟶ 𝟙_`. -/
axiom tdiscard (X : Objₜ) : Homₜ X 𝟙_ₜ

local notation "Δₜ" => tcopy
local notation "εₜ" => tdiscard

/-! ## Axioms: copy-discard -/

/-- Copying, then discarding the first copy, does nothing (up to the left unitor). -/
@[simp] axiom counit_comul (X : Objₜ) : (εₜ X ⊗ₘₜ 𝟙ₜ X) ⊚ Δₜ X = λ⁻¹ₜ X

/-- Copying, then discarding the second copy, does nothing (up to the right unitor). -/
@[simp] axiom comul_counit (X : Objₜ) : (𝟙ₜ X ⊗ₘₜ εₜ X) ⊚ Δₜ X = ρ⁻¹ₜ X

/-- Copying is coassociative. -/
axiom comul_assoc (X : Objₜ) :
    (𝟙ₜ X ⊗ₘₜ Δₜ X) ⊚ Δₜ X = αₜ X X X ⊚ (Δₜ X ⊗ₘₜ 𝟙ₜ X) ⊚ Δₜ X

/-- Copying is commutative: swapping the two copies does nothing. -/
@[simp] axiom comul_comm (X : Objₜ) : βₜ X X ⊚ Δₜ X = Δₜ X

/-- Copying a tensor product is copying each factor, then exchanging the two middle factors. -/
axiom copy_tensor (X Y : Objₜ) :
    Δₜ (X ⊗ₒₜ Y) = α⁻¹ₜ X Y (X ⊗ₒₜ Y) ⊚ (𝟙ₜ X ⊗ₘₜ (αₜ Y X Y ⊚ (βₜ X Y ⊗ₘₜ 𝟙ₜ Y) ⊚ α⁻¹ₜ X Y Y)) ⊚
      αₜ X X (Y ⊗ₒₜ Y) ⊚ (Δₜ X ⊗ₘₜ Δₜ Y)

/-- Discarding a tensor product is discarding each factor. -/
axiom discard_tensor (X Y : Objₜ) : εₜ (X ⊗ₒₜ Y) = λₜ 𝟙_ₜ ⊚ (εₜ X ⊗ₘₜ εₜ Y)

/-- Discarding the unit object does nothing. -/
@[simp] axiom discard_unit : εₜ 𝟙_ₜ = 𝟙ₜ 𝟙_ₜ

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

section

attribute [local instance] toCategory toMonoidalCategory toSymmetricCategory

/-- The comonoid structure of `X` in `toMonoidalCategory`. A definition, not an instance, like
`toCategory`. -/
@[instance_reducible] noncomputable def toComonObj (X : Objₜ) : ComonObj X where
  counit := εₜ X
  comul := Δₜ X
  counit_comul := counit_comul (X := X)
  comul_counit := comul_counit (X := X)
  comul_assoc := (comul_assoc (X := X)).trans (comp_assoc ..).symm

attribute [local instance] toComonObj

/-- The copy-discard structure of `toSymmetricCategory`. A definition, not an instance, like
`toCategory`. -/
@[instance_reducible] noncomputable def toCopyDiscardCategory : CopyDiscardCategory Objₜ where
  toSymmetricCategory := toSymmetricCategory
  comonObj := toComonObj
  isCommComonObj X := ⟨comul_comm (X := X)⟩
  copy_tensor X Y := by
    refine (copy_tensor (X := X) (Y := Y)).trans ?_
    change _ = ((((α⁻¹ₜ X Y (X ⊗ₒₜ Y) ⊚ (𝟙ₜ X ⊗ₘₜ αₜ Y X Y)) ⊚ (𝟙ₜ X ⊗ₘₜ (βₜ X Y ⊗ₘₜ 𝟙ₜ Y))) ⊚
      (𝟙ₜ X ⊗ₘₜ α⁻¹ₜ X Y Y)) ⊚ αₜ X X (Y ⊗ₒₜ Y)) ⊚ (Δₜ X ⊗ₘₜ Δₜ Y)
    simp only [comp_assoc, tensorHom_comp_tensorHom_assoc, id_comp]
  discard_tensor X Y := discard_tensor (X := X) (Y := Y)
  copy_unit := copy_unit
  discard_unit := discard_unit

end

/-! ## Axioms: Markov -/

/-- Discarding is natural: discarding after any morphism is discarding (the morphisms are
normalized, like Markov kernels). -/
@[simp] axiom discard_natural {X Y : Objₜ} (f : Homₜ X Y) : εₜ Y ⊚ f = εₜ X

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

section

attribute [local instance] toCategory toMonoidalCategory toSymmetricCategory toCopyDiscardCategory

/-- The Markov structure of `toCopyDiscardCategory`. A definition, not an instance, like
`toCategory`. -/
@[instance_reducible] noncomputable def toMarkovCategory : MarkovCategory Objₜ where
  toCopyDiscardCategory := toCopyDiscardCategory
  discard_natural f := discard_natural (f := f)

end

end StructureTemplate.CopyDiscard
