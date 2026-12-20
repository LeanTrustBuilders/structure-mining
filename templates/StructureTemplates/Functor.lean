import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# API template: functor between two families

A map `Fₜ` from the morphisms of one family to those of another (and `Fobjₜ` on the objects) that
preserves composition and identities: the functor laws and what they give (images of sections,
retractions and isomorphisms, the reassociated forms, the `Functor` structure on the two families'
categories), with three optional blocks: faithful (`Fₜ` is injective, so the source is a
subcategory of the target and gets its laws from the target's), groupoid (`Fₜ` preserves
inverses, which follows from the laws) and duality (`Fₜ` commutes with the duals).

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the two families' types and operations. For deterministic
   kernels, with the measurable maps as the source:
   `local notation "Hom'ₜ" => ProbabilityTheory.Kernel`,
   `local infixr:80 " ⊙ " => ProbabilityTheory.Kernel.comp`,
   `local notation "Fₜ " f:max => ProbabilityTheory.Kernel.deterministic f.1 f.2` (see
   `Examples/KernelDeterministic.lean`). Declare the variables before the notations that name
   them: a local notation can name a section variable declared above it, not one declared below
   it. The derived part always applies the notations, so they may take their arguments
   (`local notation "Fobjₜ " X:max => X`); point those with two arguments (`Homₜ X Y`) at a
   constant instead (`@Quiver.Hom MeasCat _`): the pretty-printer drops the space between two
   arguments of a notation, which Mathlib's whitespace linter flags.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The category axioms of each side come from its category
   API (template `Category`). The derived proofs pass arguments to the axioms by name
   (`map_comp (g := g) (f := f)`), so an extra explicit argument of the family's theorems does not
   break them. Drop the blocks that do not apply.
4. **Rename** to the family's conventions. The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`: the `simp` attributes here may not suit the family's simp set.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects and morphisms live in `Type` here; use the families' universes (`Type u`,
  `Sort u`, several of them).
* **Hypotheses.** Add the hypotheses the families need, to the signature (instances on each object,
  such as `[MeasurableSpace α]`, a context of variables) or to single statements.
* **Objects.** An object need not be a type, and the two families may have the same objects (the
  measurable spaces, for measurable maps and kernels): `toCategory`, `toCategory'` and `toFunctor`
  name their instances explicitly, so they do not meet. A monoid is a category with one object
  (`Objₜ := Unit`, `Homₜ X Y := M`, `g ⊚ f := g * f`): a semigroup of Markov kernels `t ↦ P t` is a
  functor from `(ℝ≥0, +, 0)` to the kernels on one space, with `Fobjₜ` constant. A map on objects
  that is the identity is `local notation "Fobjₜ" X:max => X`.
* **What the families already have.** When a side is already a Mathlib category (`MeasCat`,
  `SFinKer`, a `ModuleCat`), use it: point its notations at `≫` (reversed) and `𝟙`, drop its
  `toCategory`, and build `toFunctor` on its instance.
* **Names.** Follow the families and Mathlib. Mathlib's `Functor.map_comp` pushes `Fₜ` inward, as
  `map_comp` does here; families often state the other direction as their simp lemma
  (`Kernel.deterministic_comp_deterministic`, `TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny`), which
  is `map_comp_map` here: keep one of them simp. Faithfulness is often an injectivity lemma
  (`ofIsogeny_injective`) or an equivalence (`LinearMap.toMatrix` is a linear equivalence), and
  `map_dual` is `TauCeti.Isogeny.Hom.dual_ofIsogeny`, oriented the other way.
* **Module system.** Under Lean's module system the families' definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the families' simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the families need beyond the template; if it is general, it may belong
  in the template too.

## Families

`ProbabilityTheory.Kernel.deterministic` (measurable maps to kernels:
`deterministic_comp_deterministic`, and `Kernel.id` is `deterministic id`), `LinearMap.toMatrix`
(linear maps between modules with bases to matrices: `toMatrix_comp`, `toMatrix_id`; faithful),
`TauCeti.Isogeny.Hom.ofIsogeny` (isogenies into their carrier: `ofIsogeny_comp_ofIsogeny`,
`ofIsogeny_injective`, `dual_ofIsogeny`), a Markov semigroup (a monoid into kernels, which Mathlib
does not define).
-/

namespace StructureTemplate.Functor

open CategoryTheory

/-! ## Signature -/

/-- The objects of the source. -/
axiom TObj : Type
/-- The morphisms of the source from `X` to `Y`. -/
axiom THom : TObj → TObj → Type
/-- Composition in the source: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `X` in the source. -/
axiom tid (X : TObj) : THom X X
/-- The objects of the target. -/
axiom TObj' : Type
/-- The morphisms of the target from `X` to `Y`. -/
axiom THom' : TObj' → TObj' → Type
/-- Composition in the target: `g ⊙ f` is `f` followed by `g`. -/
axiom tcomp' {X Y Z : TObj'} : THom' Y Z → THom' X Y → THom' X Z
/-- The identity of `X` in the target. -/
axiom tid' (X : TObj') : THom' X X
/-- The map on objects. -/
axiom tobj : TObj → TObj'
/-- The map on morphisms. -/
axiom tmap {X Y : TObj} : THom X Y → THom' (tobj X) (tobj Y)

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local notation "Obj'ₜ" => TObj'
local notation "Hom'ₜ" => THom'
local infixr:80 " ⊙ " => tcomp'
local notation "𝟙'ₜ" => tid'
local notation "Fobjₜ" => tobj
local notation "Fₜ" => tmap

/-! ## Axioms: category -/

axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Axioms: target category -/

axiom comp_assoc' {W X Y Z : Obj'ₜ} (h : Hom'ₜ Y Z) (g : Hom'ₜ X Y) (f : Hom'ₜ W X) :
    (h ⊙ g) ⊙ f = h ⊙ g ⊙ f

@[simp] axiom id_comp' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : 𝟙'ₜ Y ⊙ f = f

@[simp] axiom comp_id' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : f ⊙ 𝟙'ₜ X = f

/-! ## Axioms: functor -/

/-- The image of a composite is the composite of the images. -/
@[simp] axiom map_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) :
    Fₜ (g ⊚ f) = Fₜ g ⊙ Fₜ f

/-- The image of an identity is the identity. -/
@[simp] axiom map_id (X : Objₜ) : Fₜ (𝟙ₜ X) = 𝟙'ₜ (Fobjₜ X)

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

/-! ## Axioms: faithful -/

/-- `Fₜ` is injective on the morphisms between two objects. -/
axiom map_injective {X Y : Objₜ} : Function.Injective (fun f : Homₜ X Y => Fₜ f)

/-! ## Derived: faithful -/

@[simp] theorem map_inj {f g : Homₜ X Y} : Fₜ f = Fₜ g ↔ f = g :=
  map_injective.eq_iff

/-- Faithful functors reflect monomorphisms. -/
theorem cancel_left_of_map {f : Homₜ X Y}
    (hf : ∀ {W' : Obj'ₜ} (u v : Hom'ₜ W' (Fobjₜ X)), Fₜ f ⊙ u = Fₜ f ⊙ v → u = v)
    {a b : Homₜ W X} (h : f ⊚ a = f ⊚ b) : a = b :=
  map_injective (hf _ _ (by rw [← map_comp, h, map_comp]))

/-- Faithful functors reflect epimorphisms. -/
theorem cancel_right_of_map {f : Homₜ X Y}
    (hf : ∀ {Z' : Obj'ₜ} (u v : Hom'ₜ (Fobjₜ Y) Z'), u ⊙ Fₜ f = v ⊙ Fₜ f → u = v)
    {a b : Homₜ Y Z} (h : a ⊚ f = b ⊚ f) : a = b :=
  map_injective (hf _ _ (by rw [← map_comp, h, map_comp]))

/-- The source is a subcategory of the target: its associativity follows from the target's, so a
family can take it from there instead of proving it. -/
theorem comp_assoc_of_faithful (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  map_injective (by simp only [map_comp, comp_assoc'])

theorem id_comp_of_faithful (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  map_injective (by simp only [map_comp, map_id, id_comp'])

theorem comp_id_of_faithful (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  map_injective (by simp only [map_comp, map_id, comp_id'])

theorem faithful_toFunctor :
    @CategoryTheory.Functor.Faithful Objₜ toCategory Obj'ₜ toCategory' toFunctor :=
  @CategoryTheory.Functor.Faithful.mk Objₜ toCategory Obj'ₜ toCategory' toFunctor
    fun h => map_injective h

/-! ## Signature: groupoid -/

/-- The inverse in the source. -/
axiom tinv {X Y : Objₜ} : Homₜ X Y → Homₜ Y X
/-- The inverse in the target. -/
axiom tinv' {X Y : Obj'ₜ} : Hom'ₜ X Y → Hom'ₜ Y X

local postfix:max "⁻¹ₜ" => tinv
local postfix:max "⁻¹'ₜ" => tinv'

/-! ## Axioms: groupoid -/

@[simp] axiom inv_comp_self {X Y : Objₜ} (f : Homₜ X Y) : f⁻¹ₜ ⊚ f = 𝟙ₜ X

@[simp] axiom comp_inv_self {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ f⁻¹ₜ = 𝟙ₜ Y

@[simp] axiom inv_comp_self' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : f⁻¹'ₜ ⊙ f = 𝟙'ₜ X

@[simp] axiom comp_inv_self' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : f ⊙ f⁻¹'ₜ = 𝟙'ₜ Y

/-! ## Derived: groupoid -/

/-- A functor between groupoids preserves inverses. -/
@[simp] theorem map_inv (f : Homₜ X Y) : Fₜ f⁻¹ₜ = (Fₜ f)⁻¹'ₜ :=
  (eq_map_of_comp_eq_id (comp_inv_self (f := f)) (inv_comp_self' (f := Fₜ f))).symm

/-! ## Signature: duality -/

/-- The dual in the source. -/
axiom tdual {X Y : Objₜ} : Homₜ X Y → Homₜ Y X
/-- The dual in the target. -/
axiom tdual' {X Y : Obj'ₜ} : Hom'ₜ X Y → Hom'ₜ Y X

local notation "dualₜ" => tdual
local notation "dual'ₜ" => tdual'

/-! ## Axioms: duality -/

/-- `Fₜ` commutes with the duals. -/
@[simp] axiom map_dual {X Y : Objₜ} (f : Homₜ X Y) : Fₜ (dualₜ f) = dual'ₜ (Fₜ f)

@[simp] axiom dual_dual' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : dual'ₜ (dual'ₜ f) = f

@[simp] axiom dual_comp' {X Y Z : Obj'ₜ} (g : Hom'ₜ Y Z) (f : Hom'ₜ X Y) :
    dual'ₜ (g ⊙ f) = dual'ₜ f ⊙ dual'ₜ g

/-! ## Derived: duality -/

theorem map_dual_dual (f : Homₜ X Y) : Fₜ (dualₜ (dualₜ f)) = Fₜ f := by
  rw [map_dual, map_dual, dual_dual']

theorem map_dual_comp (g : Homₜ Y Z) (f : Homₜ X Y) :
    Fₜ (dualₜ (g ⊚ f)) = Fₜ (dualₜ f) ⊙ Fₜ (dualₜ g) := by
  simp only [map_dual, map_comp, dual_comp']

/-- When `Fₜ` is faithful, the duality laws of the source follow from the target's. -/
theorem dual_dual_of_faithful (f : Homₜ X Y) : dualₜ (dualₜ f) = f :=
  map_injective (map_dual_dual f)

theorem dual_comp_of_faithful (g : Homₜ Y Z) (f : Homₜ X Y) :
    dualₜ (g ⊚ f) = dualₜ f ⊚ dualₜ g :=
  map_injective (by simp only [map_dual_comp, map_comp])

end StructureTemplate.Functor
