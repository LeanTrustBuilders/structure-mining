import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# API template: action along morphisms (`map` and `comap`)

A family over the objects of a category (subobjects, structures, extensions, …), pushed forward
along a morphism by `map` and pulled back by `comap`: functoriality and what it gives (injectivity
along retractions, the equivalence along an isomorphism), with two optional blocks: Galois
connection (the family is a complete lattice and `map f` is left adjoint to `comap f`) and Frobenius
reciprocity.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For subgroups along group
   homomorphisms: `local notation "Homₜ" => MonoidHom`, `local infixr:80 " ⊚ " => MonoidHom.comp`,
   `local notation "𝟙ₜ" => MonoidHom.id`, `local notation "Fibₜ" => Subgroup`,
   `local notation "mapₜ" => fun f a => Subgroup.map f a`, and so on. Declare the variables before
   the notations that name them: a local notation can name a section variable declared above it,
   not one declared below it. In a `variable` line, write the type out rather than use such a
   notation: there it elaborates to `sorry`, with no error at that line.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The derived proofs pass arguments to the axioms by name
   (`map_comp (g := g) (f := f)`), so an extra explicit argument of the family's theorems does not
   break them. Drop the blocks that do not apply: a family with only `map` drops everything about
   `comap`.
4. **Rename** to the family's conventions. The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`.

When the laws hold only up to a sameness (`comap id` is equivalent to the identity, not equal to
it), use the template `Sameness` instead: functoriality then holds on the quotient.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects and morphisms live in `Type` here; use the family's universes (`Type u`,
  `Sort u`, several of them).
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object,
  such as `[W.IsElliptic]`, a context of variables) or to single statements (a condition on the
  morphisms, a nonzero degree).
* **Two categories.** `map` and `comap` need not act along the same morphisms: an extension of `G`
  by `M` is pushed out along `M →*[G] N` and pulled back along pairs `(φ, hφ)` of a group morphism
  and a compatibility. The blocks of `map` and of `comap` are independent: give each its own copy of
  the morphism signature, and drop the blocks that use both (Galois connection, Frobenius). With two
  categories, the actions may commute (`comapₜ φ (mapₜ f a) = mapₜ f (comapₜ φ a)`), an addition
  worth stating.
* **Morphisms that carry a proof.** When a morphism is a pair `(φ, hφ)`, make the proofs for the
  identity and for a composite default arguments, as the family does: a `fun _ _ => rfl` written
  inside a statement can make `rw` fail.
* **Names.** Follow the family and Mathlib: some families name the law between functions `map_comp`
  and the applied one `map_comp_apply`, where this file has `map_comp'` and `map_comp`.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.
-/

namespace StructureTemplate.Action

/-! ## Signature -/

/-- The objects. -/
axiom TObj : Type
/-- The morphisms from `X` to `Y`. -/
axiom THom : TObj → TObj → Type
/-- Composition: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `X`. -/
axiom tid (X : TObj) : THom X X
/-- The family over each object. -/
axiom TFib : TObj → Type
/-- Pushing forward along a morphism. -/
axiom tmap {X Y : TObj} (f : THom X Y) : TFib X → TFib Y
/-- Pulling back along a morphism. -/
axiom tcomap {X Y : TObj} (f : THom X Y) : TFib Y → TFib X

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local notation "Fibₜ" => TFib
local notation "mapₜ" => tmap
local notation "comapₜ" => tcomap

/-! ## Axioms: functoriality of `map` -/

@[simp] axiom map_id {X : Objₜ} (a : Fibₜ X) : mapₜ (𝟙ₜ X) a = a

axiom map_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) (a : Fibₜ X) :
    mapₜ (g ⊚ f) a = mapₜ g (mapₜ f a)

/-! ## Axioms: functoriality of `comap` -/

@[simp] axiom comap_id {X : Objₜ} (b : Fibₜ X) : comapₜ (𝟙ₜ X) b = b

axiom comap_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) (c : Fibₜ Z) :
    comapₜ (g ⊚ f) c = comapₜ f (comapₜ g c)

variable {X Y Z : Objₜ}

/-! ## Derived: functoriality -/

@[simp] theorem map_map (g : Homₜ Y Z) (f : Homₜ X Y) (a : Fibₜ X) :
    mapₜ g (mapₜ f a) = mapₜ (g ⊚ f) a :=
  (map_comp (g := g) (f := f) (a := a)).symm

@[simp] theorem comap_comap (g : Homₜ Y Z) (f : Homₜ X Y) (c : Fibₜ Z) :
    comapₜ f (comapₜ g c) = comapₜ (g ⊚ f) c :=
  (comap_comp (g := g) (f := f) (c := c)).symm

theorem map_id' (X : Objₜ) : mapₜ (𝟙ₜ X) = id :=
  funext fun a => map_id (a := a)

theorem map_comp' (g : Homₜ Y Z) (f : Homₜ X Y) : mapₜ (g ⊚ f) = mapₜ g ∘ mapₜ f :=
  funext fun a => map_comp (g := g) (f := f) (a := a)

theorem comap_id' (X : Objₜ) : comapₜ (𝟙ₜ X) = id :=
  funext fun b => comap_id (b := b)

theorem comap_comp' (g : Homₜ Y Z) (f : Homₜ X Y) : comapₜ (g ⊚ f) = comapₜ f ∘ comapₜ g :=
  funext fun c => comap_comp (g := g) (f := f) (c := c)

/-- Along a morphism with a retraction, `map` is injective. -/
theorem map_injective_of_retraction {f : Homₜ X Y} {g : Homₜ Y X} (h : g ⊚ f = 𝟙ₜ X) :
    Function.Injective (mapₜ f) :=
  Function.LeftInverse.injective (g := mapₜ g) fun a => by rw [← map_comp, h, map_id]

/-- Along a morphism with a section, `map` is surjective. -/
theorem map_surjective_of_section {f : Homₜ X Y} {g : Homₜ Y X} (h : f ⊚ g = 𝟙ₜ Y) :
    Function.Surjective (mapₜ f) :=
  Function.RightInverse.surjective (g := mapₜ g) fun b => by rw [← map_comp, h, map_id]

/-- Along a morphism with a section, `comap` is injective. -/
theorem comap_injective_of_section {f : Homₜ X Y} {g : Homₜ Y X} (h : f ⊚ g = 𝟙ₜ Y) :
    Function.Injective (comapₜ f) :=
  Function.LeftInverse.injective (g := comapₜ g) fun b => by rw [← comap_comp, h, comap_id]

/-- Along a morphism with a retraction, `comap` is surjective. -/
theorem comap_surjective_of_retraction {f : Homₜ X Y} {g : Homₜ Y X} (h : g ⊚ f = 𝟙ₜ X) :
    Function.Surjective (comapₜ f) :=
  Function.RightInverse.surjective (g := comapₜ g) fun a => by rw [← comap_comp, h, comap_id]

/-- Along an isomorphism, `map` is an equivalence. -/
noncomputable def mapEquiv (f : Homₜ X Y) (g : Homₜ Y X) (h₁ : g ⊚ f = 𝟙ₜ X) (h₂ : f ⊚ g = 𝟙ₜ Y) :
    Fibₜ X ≃ Fibₜ Y where
  toFun := mapₜ f
  invFun := mapₜ g
  left_inv a := by rw [← map_comp, h₁, map_id]
  right_inv b := by rw [← map_comp, h₂, map_id]

@[simp] theorem mapEquiv_apply (f : Homₜ X Y) (g : Homₜ Y X) (h₁ : g ⊚ f = 𝟙ₜ X)
    (h₂ : f ⊚ g = 𝟙ₜ Y) (a : Fibₜ X) : mapEquiv f g h₁ h₂ a = mapₜ f a :=
  rfl

@[simp] theorem mapEquiv_symm_apply (f : Homₜ X Y) (g : Homₜ Y X) (h₁ : g ⊚ f = 𝟙ₜ X)
    (h₂ : f ⊚ g = 𝟙ₜ Y) (b : Fibₜ Y) : (mapEquiv f g h₁ h₂).symm b = mapₜ g b :=
  rfl

/-! ## Signature: order -/

/-- The family over each object is a complete lattice. -/
axiom instCompleteLattice (X : Objₜ) : CompleteLattice (Fibₜ X)

noncomputable instance (X : Objₜ) : CompleteLattice (Fibₜ X) := instCompleteLattice X

/-! ## Axioms: Galois connection -/

/-- `map f` is left adjoint to `comap f`. -/
axiom gc_map_comap {X Y : Objₜ} (f : Homₜ X Y) : GaloisConnection (mapₜ f) (comapₜ f)

/-! ## Derived: Galois connection -/

theorem map_le_iff_le_comap {f : Homₜ X Y} {a : Fibₜ X} {b : Fibₜ Y} :
    mapₜ f a ≤ b ↔ a ≤ comapₜ f b :=
  gc_map_comap (f := f) a b

theorem map_mono (f : Homₜ X Y) : Monotone (mapₜ f) :=
  (gc_map_comap (f := f)).monotone_l

theorem comap_mono (f : Homₜ X Y) : Monotone (comapₜ f) :=
  (gc_map_comap (f := f)).monotone_u

theorem le_comap_map (f : Homₜ X Y) (a : Fibₜ X) : a ≤ comapₜ f (mapₜ f a) :=
  (gc_map_comap (f := f)).le_u_l a

theorem map_comap_le (f : Homₜ X Y) (b : Fibₜ Y) : mapₜ f (comapₜ f b) ≤ b :=
  (gc_map_comap (f := f)).l_u_le b

@[simp] theorem map_bot (f : Homₜ X Y) : mapₜ f ⊥ = ⊥ :=
  (gc_map_comap (f := f)).l_bot

@[simp] theorem comap_top (f : Homₜ X Y) : comapₜ f ⊤ = ⊤ :=
  (gc_map_comap (f := f)).u_top

theorem map_sup (f : Homₜ X Y) (a a' : Fibₜ X) : mapₜ f (a ⊔ a') = mapₜ f a ⊔ mapₜ f a' :=
  (gc_map_comap (f := f)).l_sup

theorem comap_inf (f : Homₜ X Y) (b b' : Fibₜ Y) :
    comapₜ f (b ⊓ b') = comapₜ f b ⊓ comapₜ f b' :=
  (gc_map_comap (f := f)).u_inf

theorem map_iSup {ι : Sort*} (f : Homₜ X Y) (a : ι → Fibₜ X) :
    mapₜ f (⨆ i, a i) = ⨆ i, mapₜ f (a i) :=
  (gc_map_comap (f := f)).l_iSup

theorem comap_iInf {ι : Sort*} (f : Homₜ X Y) (b : ι → Fibₜ Y) :
    comapₜ f (⨅ i, b i) = ⨅ i, comapₜ f (b i) :=
  (gc_map_comap (f := f)).u_iInf

@[simp] theorem map_comap_map (f : Homₜ X Y) (a : Fibₜ X) :
    mapₜ f (comapₜ f (mapₜ f a)) = mapₜ f a :=
  (gc_map_comap (f := f)).l_u_l_eq_l a

@[simp] theorem comap_map_comap (f : Homₜ X Y) (b : Fibₜ Y) :
    comapₜ f (mapₜ f (comapₜ f b)) = comapₜ f b :=
  (gc_map_comap (f := f)).u_l_u_eq_u b

/-- Along an isomorphism, pulling back is pushing forward along the inverse. -/
theorem comap_eq_map_of_iso {f : Homₜ X Y} {g : Homₜ Y X} (h₁ : g ⊚ f = 𝟙ₜ X) (h₂ : f ⊚ g = 𝟙ₜ Y)
    (b : Fibₜ Y) : comapₜ f b = mapₜ g b := by
  apply le_antisymm
  · calc comapₜ f b = mapₜ g (mapₜ f (comapₜ f b)) := by rw [← map_comp, h₁, map_id]
      _ ≤ mapₜ g b := map_mono g (map_comap_le f b)
  · rw [← map_le_iff_le_comap, ← map_comp, h₂, map_id]

/-! ## Axioms: Frobenius reciprocity -/

/-- Frobenius reciprocity (true for sets, subgroups, submodules, filters; not for every family). -/
axiom map_inf_comap {X Y : Objₜ} (f : Homₜ X Y) (a : Fibₜ X) (b : Fibₜ Y) :
    mapₜ f (a ⊓ comapₜ f b) = mapₜ f a ⊓ b

/-! ## Derived: Frobenius reciprocity -/

theorem map_comap_eq (f : Homₜ X Y) (b : Fibₜ Y) : mapₜ f (comapₜ f b) = mapₜ f ⊤ ⊓ b := by
  rw [← map_inf_comap, top_inf_eq]

/-- When `map f` reaches everything, `map f` undoes `comap f`. -/
theorem map_comap_eq_self {f : Homₜ X Y} (h : mapₜ f ⊤ = ⊤) (b : Fibₜ Y) :
    mapₜ f (comapₜ f b) = b := by
  rw [map_comap_eq, h, top_inf_eq]

end StructureTemplate.Action
