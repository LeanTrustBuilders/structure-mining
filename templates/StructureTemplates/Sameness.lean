import Mathlib.CategoryTheory.Category.Basic

/-!
# API template: laws up to a sameness

Two settings where the laws of a structure hold only up to a sameness `≈`, a relation the family
already has (a setoid, homotopy, isomorphism of extensions, …):

* **Morphisms up to a sameness.** Composition and identities whose category laws (and, optionally,
  inverse laws) hold up to `≈`, where `≈` is an equivalence compatible with composition: equivalences
  of categories, homotopy equivalences, cospans composed by pushouts. The morphisms up to `≈` form an
  honest category (a groupoid with the inverse block), in which the laws are equations.
* **An action up to a sameness.** `map` and `comap` along the morphisms of a category whose
  functoriality holds up to a sameness `≋` on the fibres, compatible with `map` and `comap`: group
  extensions built from factor sets, where `comap id X` is equivalent to `X`, not equal to it. On the
  classes up to `≋`, `map` and `comap` are honest functors.

Coherent data (named associators and unitors, the pentagon: a bicategory or a pseudofunctor) is not
part of this template.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types, operations and sameness, e.g.
   `local infix:50 " ≋ₜ " => fun a b => (TauCeti.TopologicalGroupExtension.continuousEquivSetoid _ _).r a b`.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders. For a sameness given as a setoid, reflexivity, symmetry and transitivity are its
   `refl`, `symm` and `trans`. Drop the part that does not apply.
4. **Rename** to the family's conventions. Every other declaration then compiles unchanged.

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

namespace StructureTemplate.Sameness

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

/-! ## Signature: morphisms up to a sameness -/

/-- The sameness of parallel morphisms. -/
axiom tsame {X Y : Objₜ} : Homₜ X Y → Homₜ X Y → Prop

local infix:50 " ≈ₜ " => tsame

/-! ## Axioms: morphisms up to a sameness -/

axiom same_refl {X Y : Objₜ} (f : Homₜ X Y) : f ≈ₜ f

axiom same_symm {X Y : Objₜ} {f g : Homₜ X Y} : f ≈ₜ g → g ≈ₜ f

axiom same_trans {X Y : Objₜ} {f g h : Homₜ X Y} : f ≈ₜ g → g ≈ₜ h → f ≈ₜ h

/-- The sameness is compatible with composition. -/
axiom same_comp {X Y Z : Objₜ} {f f' : Homₜ X Y} {g g' : Homₜ Y Z} :
    f ≈ₜ f' → g ≈ₜ g' → g ⊚ f ≈ₜ g' ⊚ f'

axiom comp_assoc_same {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f ≈ₜ h ⊚ g ⊚ f

axiom id_comp_same {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f ≈ₜ f

axiom comp_id_same {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X ≈ₜ f

variable {W X Y Z : Objₜ}

/-! ## Derived: morphisms up to a sameness -/

/-- The sameness of morphisms from `X` to `Y`, as a setoid. -/
@[instance_reducible] def homSetoid (X Y : Objₜ) : Setoid (Homₜ X Y) :=
  ⟨tsame, ⟨same_refl, same_symm, same_trans⟩⟩

attribute [local instance] homSetoid

theorem same_comp_left (h : Homₜ Y Z) {f f' : Homₜ X Y} (e : f ≈ₜ f') : h ⊚ f ≈ₜ h ⊚ f' :=
  same_comp e (same_refl h)

theorem same_comp_right {g g' : Homₜ Y Z} (e : g ≈ₜ g') (f : Homₜ X Y) : g ⊚ f ≈ₜ g' ⊚ f :=
  same_comp (same_refl f) e

/-- The morphisms up to the sameness. -/
abbrev QHom (X Y : Objₜ) : Type :=
  Quotient (homSetoid X Y)

/-- The class of a morphism. -/
def mk (f : Homₜ X Y) : QHom X Y :=
  Quotient.mk _ f

theorem mk_eq_mk {f g : Homₜ X Y} : mk f = mk g ↔ f ≈ₜ g :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem mk_surjective : Function.Surjective (mk : Homₜ X Y → QHom X Y) :=
  Quotient.mk_surjective

/-- Composition of classes. -/
noncomputable def qcomp : QHom Y Z → QHom X Y → QHom X Z :=
  Quotient.map₂ (fun g f => g ⊚ f) fun _ _ hg _ _ hf => same_comp hf hg

/-- The class of the identity. -/
noncomputable def qid (X : Objₜ) : QHom X X :=
  mk (𝟙ₜ X)

@[simp] theorem qcomp_mk (g : Homₜ Y Z) (f : Homₜ X Y) : qcomp (mk g) (mk f) = mk (g ⊚ f) :=
  rfl

theorem qcomp_assoc (h : QHom Y Z) (g : QHom X Y) (f : QHom W X) :
    qcomp (qcomp h g) f = qcomp h (qcomp g f) :=
  Quotient.inductionOn₃ h g f fun h g f => Quotient.sound (comp_assoc_same h g f)

@[simp] theorem qid_comp (f : QHom X Y) : qcomp (qid Y) f = f :=
  Quotient.inductionOn f fun f => Quotient.sound (id_comp_same f)

@[simp] theorem qcomp_id (f : QHom X Y) : qcomp f (qid X) = f :=
  Quotient.inductionOn f fun f => Quotient.sound (comp_id_same f)

/-- The category of morphisms up to the sameness (`f ≫ g` is `qcomp g f`). A definition, not an
instance: the objects may carry other categories. (`noncomputable` because the template's
operations are axioms; a family whose operations compute drops it.) -/
@[instance_reducible] noncomputable def quotientCategory : CategoryTheory.Category Objₜ where
  Hom := QHom
  id := qid
  comp f g := qcomp g f
  id_comp f := qcomp_id f
  comp_id f := qid_comp f
  assoc f g h := (qcomp_assoc h g f).symm

/-! ## Signature: inverses up to a sameness -/

/-- The inverse. -/
axiom tinv {X Y : Objₜ} : Homₜ X Y → Homₜ Y X

local postfix:max "⁻¹ₜ" => tinv

/-! ## Axioms: inverses up to a sameness -/

/-- The sameness is compatible with the inverse. -/
axiom same_inv {X Y : Objₜ} {f f' : Homₜ X Y} : f ≈ₜ f' → f⁻¹ₜ ≈ₜ f'⁻¹ₜ

axiom inv_comp_self_same {X Y : Objₜ} (f : Homₜ X Y) : f⁻¹ₜ ⊚ f ≈ₜ 𝟙ₜ X

axiom comp_inv_self_same {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ f⁻¹ₜ ≈ₜ 𝟙ₜ Y

/-! ## Derived: inverses up to a sameness -/

/-- The inverse of a class. -/
noncomputable def qinv : QHom X Y → QHom Y X :=
  Quotient.map (fun f => f⁻¹ₜ) fun _ _ h => same_inv h

@[simp] theorem qinv_mk (f : Homₜ X Y) : qinv (mk f) = mk f⁻¹ₜ :=
  rfl

@[simp] theorem qinv_comp (f : QHom X Y) : qcomp (qinv f) f = qid X :=
  Quotient.inductionOn f fun f => Quotient.sound (inv_comp_self_same f)

@[simp] theorem qcomp_inv (f : QHom X Y) : qcomp f (qinv f) = qid Y :=
  Quotient.inductionOn f fun f => Quotient.sound (comp_inv_self_same f)

theorem same_inv_inv (f : Homₜ X Y) : f⁻¹ₜ⁻¹ₜ ≈ₜ f := by
  have e : mk f⁻¹ₜ⁻¹ₜ = mk f := by
    calc mk f⁻¹ₜ⁻¹ₜ = qcomp (mk f⁻¹ₜ⁻¹ₜ) (qid X) := (qcomp_id _).symm
      _ = qcomp (mk f⁻¹ₜ⁻¹ₜ) (qcomp (mk f⁻¹ₜ) (mk f)) := by
        rw [← qinv_mk f, qinv_comp]
      _ = qcomp (qcomp (mk f⁻¹ₜ⁻¹ₜ) (mk f⁻¹ₜ)) (mk f) := (qcomp_assoc _ _ _).symm
      _ = mk f := by rw [← qinv_mk f⁻¹ₜ, qinv_comp, qid_comp]
  exact mk_eq_mk.mp e

/-! ## Signature: an action up to a sameness -/

/-- The family over each object. -/
axiom TFib : Objₜ → Type
/-- Pushing forward along a morphism. -/
axiom tmap {X Y : Objₜ} (f : Homₜ X Y) : TFib X → TFib Y
/-- Pulling back along a morphism. -/
axiom tcomap {X Y : Objₜ} (f : Homₜ X Y) : TFib Y → TFib X
/-- The sameness on each fibre. -/
axiom tfsame {X : Objₜ} : TFib X → TFib X → Prop

local notation "Fibₜ" => TFib
local notation "mapₜ" => tmap
local notation "comapₜ" => tcomap
local infix:50 " ≋ₜ " => tfsame

/-! ## Axioms: an action up to a sameness -/

axiom fsame_refl {X : Objₜ} (a : Fibₜ X) : a ≋ₜ a

axiom fsame_symm {X : Objₜ} {a b : Fibₜ X} : a ≋ₜ b → b ≋ₜ a

axiom fsame_trans {X : Objₜ} {a b c : Fibₜ X} : a ≋ₜ b → b ≋ₜ c → a ≋ₜ c

/-- `map` respects the sameness. -/
axiom map_fsame {X Y : Objₜ} (f : Homₜ X Y) {a b : Fibₜ X} : a ≋ₜ b → mapₜ f a ≋ₜ mapₜ f b

/-- `comap` respects the sameness. -/
axiom comap_fsame {X Y : Objₜ} (f : Homₜ X Y) {a b : Fibₜ Y} : a ≋ₜ b → comapₜ f a ≋ₜ comapₜ f b

axiom map_id_fsame {X : Objₜ} (a : Fibₜ X) : mapₜ (𝟙ₜ X) a ≋ₜ a

axiom map_comp_fsame {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) (a : Fibₜ X) :
    mapₜ (g ⊚ f) a ≋ₜ mapₜ g (mapₜ f a)

axiom comap_id_fsame {X : Objₜ} (b : Fibₜ X) : comapₜ (𝟙ₜ X) b ≋ₜ b

axiom comap_comp_fsame {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) (c : Fibₜ Z) :
    comapₜ (g ⊚ f) c ≋ₜ comapₜ f (comapₜ g c)

/-! ## Derived: an action up to a sameness -/

/-- The sameness on the fibre over `X`, as a setoid. -/
@[instance_reducible] def fibSetoid (X : Objₜ) : Setoid (Fibₜ X) :=
  ⟨tfsame, ⟨fsame_refl, fsame_symm, fsame_trans⟩⟩

attribute [local instance] fibSetoid

/-- The fibre up to the sameness. -/
abbrev QFib (X : Objₜ) : Type :=
  Quotient (fibSetoid X)

/-- The class of an element of a fibre. -/
def fmk (a : Fibₜ X) : QFib X :=
  Quotient.mk _ a

theorem fmk_eq_fmk {a b : Fibₜ X} : fmk a = fmk b ↔ a ≋ₜ b :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- `map` on the classes. -/
noncomputable def qmap (f : Homₜ X Y) : QFib X → QFib Y :=
  Quotient.map (mapₜ f) fun _ _ h => map_fsame f h

/-- `comap` on the classes. -/
noncomputable def qcomap (f : Homₜ X Y) : QFib Y → QFib X :=
  Quotient.map (comapₜ f) fun _ _ h => comap_fsame f h

@[simp] theorem qmap_fmk (f : Homₜ X Y) (a : Fibₜ X) : qmap f (fmk a) = fmk (mapₜ f a) :=
  rfl

@[simp] theorem qcomap_fmk (f : Homₜ X Y) (b : Fibₜ Y) : qcomap f (fmk b) = fmk (comapₜ f b) :=
  rfl

@[simp] theorem qmap_id (a : QFib X) : qmap (𝟙ₜ X) a = a :=
  Quotient.inductionOn a fun a => Quotient.sound (map_id_fsame a)

theorem qmap_comp (g : Homₜ Y Z) (f : Homₜ X Y) (a : QFib X) :
    qmap (g ⊚ f) a = qmap g (qmap f a) :=
  Quotient.inductionOn a fun a => Quotient.sound (map_comp_fsame g f a)

@[simp] theorem qcomap_id (b : QFib X) : qcomap (𝟙ₜ X) b = b :=
  Quotient.inductionOn b fun b => Quotient.sound (comap_id_fsame b)

theorem qcomap_comp (g : Homₜ Y Z) (f : Homₜ X Y) (c : QFib Z) :
    qcomap (g ⊚ f) c = qcomap f (qcomap g c) :=
  Quotient.inductionOn c fun c => Quotient.sound (comap_comp_fsame g f c)

theorem qmap_comp' (g : Homₜ Y Z) (f : Homₜ X Y) : qmap (g ⊚ f) = qmap g ∘ qmap f :=
  funext (qmap_comp g f)

theorem qcomap_comp' (g : Homₜ Y Z) (f : Homₜ X Y) : qcomap (g ⊚ f) = qcomap f ∘ qcomap g :=
  funext (qcomap_comp g f)

end StructureTemplate.Sameness
