import Mathlib.Logic.Function.Basic

/-!
# API template: binary products and biproducts

A category whose objects have binary products: the projections, the pairing (`lift`) and its
universal property, and what they give (the product of two morphisms, the swap, the diagonal, the
associator and its inverse), with an optional block for coproducts on the same objects (`inl`, `inr`,
`desc`), as in additive families where the product is also a coproduct.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For comodule morphisms:
   `local notation "Homₜ" => TauCeti.Comodule.Hom R C`, `local infixr:35 " ×ₜ " => Prod`,
   `local notation "fstₜ" => TauCeti.Comodule.prodFst`, `local notation "liftₜ" =>
   TauCeti.Comodule.prodLift`, and so on.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The category axioms come from the family's category API
   (template `Category`). Drop the blocks that do not apply.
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

namespace StructureTemplate.Products

/-! ## Signature -/

/-- The objects. -/
axiom TObj : Type
/-- The morphisms from `X` to `Y`. -/
axiom THom : TObj → TObj → Type
/-- Composition: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `X`. -/
axiom tid (X : TObj) : THom X X
/-- The product of two objects. -/
axiom TProd : TObj → TObj → TObj
/-- The first projection. -/
axiom tfst {X Y : TObj} : THom (TProd X Y) X
/-- The second projection. -/
axiom tsnd {X Y : TObj} : THom (TProd X Y) Y
/-- The pairing of two morphisms with the same source. -/
axiom tlift {W X Y : TObj} : THom W X → THom W Y → THom W (TProd X Y)

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local infixr:35 " ×ₜ " => TProd
local notation "fstₜ" => tfst
local notation "sndₜ" => tsnd
local notation "liftₜ" => tlift

/-! ## Axioms: category -/

axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Axioms: products -/

@[simp] axiom fst_comp_lift {W X Y : Objₜ} (f : Homₜ W X) (g : Homₜ W Y) : fstₜ ⊚ liftₜ f g = f

@[simp] axiom snd_comp_lift {W X Y : Objₜ} (f : Homₜ W X) (g : Homₜ W Y) : sndₜ ⊚ liftₜ f g = g

/-- Two morphisms into a product with the same projections are equal. -/
axiom hom_ext {W X Y : Objₜ} {k k' : Homₜ W (X ×ₜ Y)} (h₁ : fstₜ ⊚ k = fstₜ ⊚ k')
    (h₂ : sndₜ ⊚ k = sndₜ ⊚ k') : k = k'

variable {V W X Y Z X' Y' X'' Y'' : Objₜ}

/-! ## Derived: products -/

theorem lift_unique {f : Homₜ W X} {g : Homₜ W Y} {k : Homₜ W (X ×ₜ Y)} (h₁ : fstₜ ⊚ k = f)
    (h₂ : sndₜ ⊚ k = g) : k = liftₜ f g :=
  hom_ext (by rw [h₁, fst_comp_lift]) (by rw [h₂, snd_comp_lift])

@[simp] theorem lift_fst_snd : liftₜ fstₜ sndₜ = 𝟙ₜ (X ×ₜ Y) :=
  (lift_unique (comp_id _) (comp_id _)).symm

@[simp] theorem lift_fst_comp_snd_comp (k : Homₜ W (X ×ₜ Y)) : liftₜ (fstₜ ⊚ k) (sndₜ ⊚ k) = k :=
  (lift_unique rfl rfl).symm

theorem lift_comp (f : Homₜ W X) (g : Homₜ W Y) (h : Homₜ V W) :
    liftₜ f g ⊚ h = liftₜ (f ⊚ h) (g ⊚ h) :=
  lift_unique (by rw [← comp_assoc, fst_comp_lift]) (by rw [← comp_assoc, snd_comp_lift])

@[simp] theorem lift_inj {f f' : Homₜ W X} {g g' : Homₜ W Y} :
    liftₜ f g = liftₜ f' g' ↔ f = f' ∧ g = g' := by
  constructor
  · intro h
    exact ⟨by rw [← fst_comp_lift f g, h, fst_comp_lift],
      by rw [← snd_comp_lift f g, h, snd_comp_lift]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The product of two morphisms. -/
noncomputable def prodMap (f : Homₜ X X') (g : Homₜ Y Y') : Homₜ (X ×ₜ Y) (X' ×ₜ Y') :=
  liftₜ (f ⊚ fstₜ) (g ⊚ sndₜ)

@[simp] theorem fst_comp_prodMap (f : Homₜ X X') (g : Homₜ Y Y') :
    fstₜ ⊚ prodMap f g = f ⊚ fstₜ :=
  fst_comp_lift _ _

@[simp] theorem snd_comp_prodMap (f : Homₜ X X') (g : Homₜ Y Y') :
    sndₜ ⊚ prodMap f g = g ⊚ sndₜ :=
  snd_comp_lift _ _

@[simp] theorem prodMap_id : prodMap (𝟙ₜ X) (𝟙ₜ Y) = 𝟙ₜ (X ×ₜ Y) := by
  simp only [prodMap, id_comp, lift_fst_snd]

@[simp] theorem prodMap_comp_lift (f : Homₜ X X') (g : Homₜ Y Y') (f' : Homₜ W X)
    (g' : Homₜ W Y) : prodMap f g ⊚ liftₜ f' g' = liftₜ (f ⊚ f') (g ⊚ g') := by
  simp only [prodMap, lift_comp, comp_assoc, fst_comp_lift, snd_comp_lift]

theorem prodMap_comp_prodMap (f : Homₜ X' X'') (g : Homₜ Y' Y'') (f' : Homₜ X X')
    (g' : Homₜ Y Y') : prodMap f g ⊚ prodMap f' g' = prodMap (f ⊚ f') (g ⊚ g') := by
  simp only [prodMap, lift_comp, comp_assoc, fst_comp_lift, snd_comp_lift]

/-- The swap of the two factors. -/
noncomputable def swap (X Y : Objₜ) : Homₜ (X ×ₜ Y) (Y ×ₜ X) :=
  liftₜ sndₜ fstₜ

@[simp] theorem fst_comp_swap : fstₜ ⊚ swap X Y = sndₜ :=
  fst_comp_lift _ _

@[simp] theorem snd_comp_swap : sndₜ ⊚ swap X Y = fstₜ :=
  snd_comp_lift _ _

@[simp] theorem swap_comp_lift (f : Homₜ W X) (g : Homₜ W Y) :
    swap X Y ⊚ liftₜ f g = liftₜ g f := by
  simp only [swap, lift_comp, snd_comp_lift, fst_comp_lift]

@[simp] theorem swap_comp_swap : swap Y X ⊚ swap X Y = 𝟙ₜ (X ×ₜ Y) := by
  simp only [swap, lift_comp, snd_comp_lift, fst_comp_lift, lift_fst_snd]

/-- The diagonal. -/
noncomputable def diag (X : Objₜ) : Homₜ X (X ×ₜ X) :=
  liftₜ (𝟙ₜ X) (𝟙ₜ X)

@[simp] theorem fst_comp_diag : fstₜ ⊚ diag X = 𝟙ₜ X :=
  fst_comp_lift _ _

@[simp] theorem snd_comp_diag : sndₜ ⊚ diag X = 𝟙ₜ X :=
  snd_comp_lift _ _

theorem diag_comp (f : Homₜ X Y) : diag Y ⊚ f = liftₜ f f := by
  simp only [diag, lift_comp, id_comp]

theorem prodMap_comp_diag (f : Homₜ X Y) : prodMap f f ⊚ diag X = diag Y ⊚ f := by
  simp only [diag, prodMap_comp_lift, lift_comp, comp_id, id_comp]

@[simp] theorem swap_comp_diag : swap X X ⊚ diag X = diag X := by
  simp only [diag, swap_comp_lift]

/-- The associator. -/
noncomputable def assoc (X Y Z : Objₜ) : Homₜ ((X ×ₜ Y) ×ₜ Z) (X ×ₜ Y ×ₜ Z) :=
  liftₜ (fstₜ ⊚ fstₜ) (liftₜ (sndₜ ⊚ fstₜ) sndₜ)

/-- The inverse of the associator. -/
noncomputable def assocInv (X Y Z : Objₜ) : Homₜ (X ×ₜ Y ×ₜ Z) ((X ×ₜ Y) ×ₜ Z) :=
  liftₜ (liftₜ fstₜ (fstₜ ⊚ sndₜ)) (sndₜ ⊚ sndₜ)

@[simp] theorem assocInv_comp_assoc (X Y Z : Objₜ) :
    assocInv X Y Z ⊚ assoc X Y Z = 𝟙ₜ ((X ×ₜ Y) ×ₜ Z) := by
  simp only [assoc, assocInv, lift_comp, comp_assoc, fst_comp_lift, snd_comp_lift,
    lift_fst_comp_snd_comp, lift_fst_snd]

@[simp] theorem assoc_comp_assocInv (X Y Z : Objₜ) :
    assoc X Y Z ⊚ assocInv X Y Z = 𝟙ₜ (X ×ₜ Y ×ₜ Z) := by
  simp only [assoc, assocInv, lift_comp, comp_assoc, fst_comp_lift, snd_comp_lift,
    lift_fst_comp_snd_comp, lift_fst_snd]

/-! ## Signature: coproducts on the same objects -/

/-- The first injection. -/
axiom tinl {X Y : Objₜ} : Homₜ X (X ×ₜ Y)
/-- The second injection. -/
axiom tinr {X Y : Objₜ} : Homₜ Y (X ×ₜ Y)
/-- The copairing of two morphisms with the same target. -/
axiom tdesc {X Y Z : Objₜ} : Homₜ X Z → Homₜ Y Z → Homₜ (X ×ₜ Y) Z

local notation "inlₜ" => tinl
local notation "inrₜ" => tinr
local notation "descₜ" => tdesc

/-! ## Axioms: coproducts -/

@[simp] axiom desc_comp_inl {X Y Z : Objₜ} (f : Homₜ X Z) (g : Homₜ Y Z) : descₜ f g ⊚ inlₜ = f

@[simp] axiom desc_comp_inr {X Y Z : Objₜ} (f : Homₜ X Z) (g : Homₜ Y Z) : descₜ f g ⊚ inrₜ = g

/-- Two morphisms out of a coproduct that agree on the injections are equal. -/
axiom hom_ext' {X Y Z : Objₜ} {k k' : Homₜ (X ×ₜ Y) Z} (h₁ : k ⊚ inlₜ = k' ⊚ inlₜ)
    (h₂ : k ⊚ inrₜ = k' ⊚ inrₜ) : k = k'

/-! ## Derived: coproducts -/

theorem desc_unique {f : Homₜ X Z} {g : Homₜ Y Z} {k : Homₜ (X ×ₜ Y) Z} (h₁ : k ⊚ inlₜ = f)
    (h₂ : k ⊚ inrₜ = g) : k = descₜ f g :=
  hom_ext' (by rw [h₁, desc_comp_inl]) (by rw [h₂, desc_comp_inr])

@[simp] theorem desc_inl_inr : descₜ inlₜ inrₜ = 𝟙ₜ (X ×ₜ Y) :=
  (desc_unique (id_comp _) (id_comp _)).symm

@[simp] theorem desc_comp_inl_comp_inr (k : Homₜ (X ×ₜ Y) Z) : descₜ (k ⊚ inlₜ) (k ⊚ inrₜ) = k :=
  (desc_unique rfl rfl).symm

theorem comp_desc (h : Homₜ Z W) (f : Homₜ X Z) (g : Homₜ Y Z) :
    h ⊚ descₜ f g = descₜ (h ⊚ f) (h ⊚ g) :=
  desc_unique (by rw [comp_assoc, desc_comp_inl]) (by rw [comp_assoc, desc_comp_inr])

@[simp] theorem desc_inj {f f' : Homₜ X Z} {g g' : Homₜ Y Z} :
    descₜ f g = descₜ f' g' ↔ f = f' ∧ g = g' := by
  constructor
  · intro h
    exact ⟨by rw [← desc_comp_inl f g, h, desc_comp_inl],
      by rw [← desc_comp_inr f g, h, desc_comp_inr]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The coproduct of two morphisms. -/
noncomputable def coprodMap (f : Homₜ X X') (g : Homₜ Y Y') : Homₜ (X ×ₜ Y) (X' ×ₜ Y') :=
  descₜ (inlₜ ⊚ f) (inrₜ ⊚ g)

@[simp] theorem coprodMap_comp_inl (f : Homₜ X X') (g : Homₜ Y Y') :
    coprodMap f g ⊚ inlₜ = inlₜ ⊚ f :=
  desc_comp_inl _ _

@[simp] theorem coprodMap_comp_inr (f : Homₜ X X') (g : Homₜ Y Y') :
    coprodMap f g ⊚ inrₜ = inrₜ ⊚ g :=
  desc_comp_inr _ _

@[simp] theorem coprodMap_id : coprodMap (𝟙ₜ X) (𝟙ₜ Y) = 𝟙ₜ (X ×ₜ Y) := by
  simp only [coprodMap, comp_id, desc_inl_inr]

theorem desc_comp_coprodMap (f : Homₜ X' Z) (g : Homₜ Y' Z) (f' : Homₜ X X') (g' : Homₜ Y Y') :
    descₜ f g ⊚ coprodMap f' g' = descₜ (f ⊚ f') (g ⊚ g') := by
  simp only [coprodMap, comp_desc, ← comp_assoc, desc_comp_inl, desc_comp_inr]

/-- The codiagonal. -/
noncomputable def codiag (X : Objₜ) : Homₜ (X ×ₜ X) X :=
  descₜ (𝟙ₜ X) (𝟙ₜ X)

@[simp] theorem codiag_comp_inl : codiag X ⊚ inlₜ = 𝟙ₜ X :=
  desc_comp_inl _ _

@[simp] theorem codiag_comp_inr : codiag X ⊚ inrₜ = 𝟙ₜ X :=
  desc_comp_inr _ _

theorem comp_codiag (f : Homₜ X Y) : f ⊚ codiag X = descₜ f f := by
  simp only [codiag, comp_desc, comp_id]

end StructureTemplate.Products
