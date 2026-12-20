import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Example: the functor template instantiated for `Kernel.deterministic`

Generated from `StructureTemplates/Functor.lean`: the source is `MeasCat` (measurable spaces and
measurable maps, Mathlib's category), the target the kernels between the same spaces, and the
functor sends a measurable map to its deterministic kernel. The axioms are Mathlib's lemmas
(`Kernel.id` is `deterministic id` by definition), and every other line is the template's,
unchanged. The blocks faithful, groupoid and duality are dropped: a deterministic kernel determines
its map only when the measurable sets separate points, kernels have no inverses, and neither side
has a duality.
-/

namespace StructureTemplate.Examples.KernelDeterministic

open CategoryTheory

/-! ## Signature -/

local notation "Objₜ" => MeasCat
local notation "Homₜ" => @Quiver.Hom MeasCat _
local notation:80 g:81 " ⊚ " f:80 => CategoryStruct.comp f g
local notation "𝟙ₜ" => CategoryStruct.id (obj := MeasCat)
local notation "Obj'ₜ" => MeasCat
local notation "Hom'ₜ" => ProbabilityTheory.Kernel
local infixr:80 " ⊙ " => ProbabilityTheory.Kernel.comp
local notation "𝟙'ₜ " X:max => (ProbabilityTheory.Kernel.id : ProbabilityTheory.Kernel X X)
local notation "Fobjₜ " X:max => X
local notation "Fₜ " f:max =>
  ProbabilityTheory.Kernel.deterministic (Subtype.val f) (Subtype.property f)

/-! ## Axioms: category -/

theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  (Category.assoc f g h).symm

@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  Category.comp_id f

@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  Category.id_comp f

/-! ## Axioms: target category -/

theorem comp_assoc' {W X Y Z : Obj'ₜ} (h : Hom'ₜ Y Z) (g : Hom'ₜ X Y) (f : Hom'ₜ W X) :
    (h ⊙ g) ⊙ f = h ⊙ g ⊙ f :=
  ProbabilityTheory.Kernel.comp_assoc h g f

@[simp] theorem id_comp' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : 𝟙'ₜ Y ⊙ f = f :=
  ProbabilityTheory.Kernel.id_comp f

@[simp] theorem comp_id' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : f ⊙ 𝟙'ₜ X = f :=
  ProbabilityTheory.Kernel.comp_id f

/-! ## Axioms: functor -/

/-- The image of a composite is the composite of the images. -/
@[simp] theorem map_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) :
    Fₜ (g ⊚ f) = Fₜ g ⊙ Fₜ f :=
  (ProbabilityTheory.Kernel.deterministic_comp_deterministic (Subtype.property f)
    (Subtype.property g)).symm

/-- The image of an identity is the identity. -/
@[simp] theorem map_id (X : Objₜ) : Fₜ (𝟙ₜ X) = 𝟙'ₜ (Fobjₜ X) :=
  rfl

variable {V W X Y Z : Objₜ}

/-! ## Derived: category -/

/-- The category of the source (`f ≫ g` is `g ⊚ f`). A definition, not an instance: the objects
may carry other categories, such as the target's. -/
@[instance_reducible] noncomputable def toCategory : Category Objₜ where
  Hom X Y := Homₜ X Y
  id X := 𝟙ₜ X
  comp f g := g ⊚ f
  id_comp f := comp_id (f := f)
  comp_id f := id_comp (f := f)
  assoc f g h := (comp_assoc (h := h) (g := g) (f := f)).symm

/-! ## Derived: target category -/

/-- The category of the target, like `toCategory`. -/
@[instance_reducible] noncomputable def toCategory' : Category Obj'ₜ where
  Hom X Y := Hom'ₜ X Y
  id X := 𝟙'ₜ X
  comp f g := g ⊙ f
  id_comp f := comp_id' (f := f)
  comp_id f := id_comp' (f := f)
  assoc f g h := (comp_assoc' (h := h) (g := g) (f := f)).symm

/-! ## Derived: functor -/

/-- The composite of the images is the image of the composite. -/
theorem map_comp_map (g : Homₜ Y Z) (f : Homₜ X Y) : Fₜ g ⊙ Fₜ f = Fₜ (g ⊚ f) :=
  (map_comp (g := g) (f := f)).symm

theorem map_comp_map_assoc {W' : Obj'ₜ} (g : Homₜ Y Z) (f : Homₜ X Y)
    (k : Hom'ₜ W' (Fobjₜ X)) : Fₜ g ⊙ Fₜ f ⊙ k = Fₜ (g ⊚ f) ⊙ k := by
  rw [← comp_assoc', map_comp]

/-- The image of a section is a section: a retraction `g` of `f` maps to a retraction. -/
theorem map_comp_map_eq_id {f : Homₜ X Y} {g : Homₜ Y X} (h : g ⊚ f = 𝟙ₜ X) :
    Fₜ g ⊙ Fₜ f = 𝟙'ₜ (Fobjₜ X) := by
  rw [← map_comp, h, map_id]

/-- The image of an isomorphism is an isomorphism. -/
theorem map_isIso {f : Homₜ X Y} (hf : ∃ g : Homₜ Y X, g ⊚ f = 𝟙ₜ X ∧ f ⊚ g = 𝟙ₜ Y) :
    ∃ g : Hom'ₜ (Fobjₜ Y) (Fobjₜ X), g ⊙ Fₜ f = 𝟙'ₜ (Fobjₜ X) ∧ Fₜ f ⊙ g = 𝟙'ₜ (Fobjₜ Y) := by
  obtain ⟨g, h₁, h₂⟩ := hf
  exact ⟨Fₜ g, map_comp_map_eq_id h₁, map_comp_map_eq_id h₂⟩

/-- The image of an inverse is an inverse of the image: a left inverse of `Fₜ f` is `Fₜ g`. -/
theorem eq_map_of_comp_eq_id {f : Homₜ X Y} {g : Homₜ Y X} (h : f ⊚ g = 𝟙ₜ Y)
    {k : Hom'ₜ (Fobjₜ Y) (Fobjₜ X)} (hk : k ⊙ Fₜ f = 𝟙'ₜ (Fobjₜ X)) : k = Fₜ g := by
  rw [← comp_id' (f := k), ← map_comp_map_eq_id h, ← comp_assoc', hk, id_comp']

/-- The functor between the two families' categories. Built with its instances named, so that it
also applies when the two families have the same objects. -/
noncomputable def toFunctor : @CategoryTheory.Functor Objₜ toCategory Obj'ₜ toCategory' :=
  @CategoryTheory.Functor.mk Objₜ toCategory Obj'ₜ toCategory' (fun X => Fobjₜ X)
    (fun {_ _} (f : Homₜ _ _) => Fₜ f) (fun X => map_id X) fun f g => map_comp (g := g) (f := f)

end StructureTemplate.Examples.KernelDeterministic
