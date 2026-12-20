import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# API template: dagger, pairings and adjoints

Two structures that meet. A **dagger** on a category: an involution `f ↦ f†ₜ` that reverses
composition (the conjugate transpose of matrices, the converse of relations, the adjoint of
operators), with the unitary, isometric, self-adjoint and normal morphisms it singles out and the
`StarMul` monoid of endomorphisms. A **pairing** `⟪x, y⟫ₜ` on the elements of each object, with
values in a commutative ring (a bilinear form, an inner product, the Weil pairing), and morphisms
applied to elements: optional blocks for biadditivity, linearity, nondegeneracy, symmetry and
alternation, and the **adjoint** law `⟪f x, y⟫ = ⟪x, f† y⟫` (the dual isogeny for the Weil pairing).
The adjoint of a nondegenerate pairing is unique, additive, reverses composition and fixes the
identities, and is involutive when the pairing is symmetric or alternating: the derived theorems
`adjoint_comp`, `adjoint_adjoint` and `adjoint_adjoint_of_alt` are the dagger axioms, proved from
the pairing. Orthogonal complements, Gram matrices and the Mathlib structures
(`LinearMap.BilinForm`, `LinearMap.IsAdjointPair`) come with it.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For finite-dimensional
   inner product spaces: `local notation "Homₜ " X:max Y:max => (X →ₗ[ℝ] Y)`,
   `local notation:80 g:81 " ⊚ " f:80 => g ∘ₗ f`, `local postfix:max "†ₜ" => LinearMap.adjoint`,
   `local notation:max "apₜ " f:max => (⇑f)`, `local notation "⟪" x ", " y "⟫ₜ" => inner ℝ x y`.
   For matrices with the conjugate transpose (the dagger alone): `Homₜ m n` is `Matrix n m R`,
   `g ⊚ f` is `g * f` and `f†ₜ` is `f.conjTranspose`. Declare the variables before the notations
   that name them: a local notation can name a section variable declared above it, not one
   declared below it.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. A family with a nondegenerate symmetric pairing and
   adjoints proves `dagger_dagger` and `dagger_comp` by the derived `adjoint_adjoint` and
   `adjoint_comp` (move the dagger block after them). The derived proofs pass arguments to the
   axioms by name (`pair_adjoint (f := f) (x := x) (y := y)`), so an extra explicit argument of the
   family's theorems does not break them. Drop the blocks that do not apply.
4. **Rename** to the family's conventions (`adjoint_inner_right`, `inner_add_left`,
   `ext_inner_left`, `conjTranspose_mul`). The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects, morphisms, elements and scalars live in `Type` here; use the family's
  universes.
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object,
  such as `[InnerProductSpace ℝ E]` and `[FiniteDimensional ℝ E]`, a context of variables) or to
  single statements. Objects that carry instances can be bundled (a structure with instance
  fields), or declared once as variables with their instances.
* **The values of the pairing.** A Weil pairing is biadditive into `ZMod N` or multiplicative into
  the roots of unity (`Additive` turns the latter into the former); an inner product over `ℂ` is
  sesquilinear: `⟪c • x, y⟫ = star c * ⟪x, y⟫` replaces `pair_smul_left`, and conjugate symmetry
  `star ⟪x, y⟫ = ⟪y, x⟫` replaces `pair_comm`, with the same proofs of `IsAdjointPair.symm` and
  `adjoint_adjoint` up to `star`. A family with no scalars (the Weil pairing over `ℤ`) drops the
  linearity blocks.
* **Two objects.** A pairing between two objects (a space and its dual) pairs `Elₜ X` with another
  family `Elₜ' X`, and the adjoint of `f : X ⟶ Y` then acts on the second ones; the derived proofs
  keep their shape. The Weil pairing pairs `E[N]` with itself.
* **Partial adjoints.** When only some morphisms have an adjoint, drop the signature `†ₜ` and work
  with `IsAdjointPair` (Mathlib's `LinearMap.IsAdjointPair`), whose API here needs no dagger.
* **What the family already has.** Linear maps are additive already: drop `apply_add`,
  `apply_smul`, `toAddMonoidHom` and `toLinearMap`. Endomorphisms with a `star` (matrices,
  `ContinuousLinearMap` on a Hilbert space) already have `IsSelfAdjoint`, `unitary` and
  `IsStarNormal`: use them instead of `IsSelfAdjoint`, `IsUnitary` and `IsNormal`, and drop `End`
  and `toStarMul`.
* **Names.** Follow the family and Mathlib: the dagger is `adjoint` for operators
  (`adjoint_adjoint`, `adjoint_comp`), `conjTranspose` for matrices, `inv` for relations
  (`SetRel.inv_inv`, `SetRel.inv_comp`), `dual` for isogenies; `ext_pair_left` is
  `ext_inner_left`.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form, and rewrite proofs that do not fit.
* **Additions.** Add what the family needs beyond the template (the adjoint of a sum, with the
  `Preadditive` block of the template `Category`); if it is general, it may belong in the template
  too.

## Mathlib cases

`LinearMap.adjoint` on finite-dimensional real inner product spaces (every block but alternation;
`Examples/InnerProductAdjoint.lean`); `ContinuousLinearMap.adjoint` on Hilbert spaces;
`LinearMap.BilinForm` with `LinearMap.IsAdjointPair` (`isAdjointPair_unique_of_nondegenerate`);
`Matrix.conjTranspose` (`conjTranspose_conjTranspose`, `conjTranspose_mul`) and `SetRel.inv`,
daggers with no pairing in sight. Outside Mathlib: the Weil pairing with the dual isogeny in Tau
Ceti (`weilPairing_eq_weilPairing_dual`, `weilPairing_self`, `weilPairing_nondegenerate`). Mathlib
has no dagger category.
-/

namespace StructureTemplate.Pairing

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

/-! ## Axioms: category -/

/-- Composition is associative. -/
axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

/-- The identity is a unit on the left. -/
@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

/-- The identity is a unit on the right. -/
@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Signature: dagger -/

/-- The dagger (the adjoint, the conjugate transpose, the converse). -/
axiom tdagger {X Y : Objₜ} : Homₜ X Y → Homₜ Y X

local postfix:max "†ₜ" => tdagger

/-! ## Axioms: dagger -/

/-- The dagger is involutive. -/
@[simp] axiom dagger_dagger {X Y : Objₜ} (f : Homₜ X Y) : f†ₜ†ₜ = f

/-- The dagger reverses composition. -/
@[simp] axiom dagger_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) :
    (g ⊚ f)†ₜ = f†ₜ ⊚ g†ₜ

variable {W X Y Z : Objₜ}

/-! ## Derived: dagger -/

@[simp] theorem dagger_id (X : Objₜ) : (𝟙ₜ X)†ₜ = 𝟙ₜ X := by
  have h := dagger_comp (g := 𝟙ₜ X) (f := (𝟙ₜ X)†ₜ)
  rw [id_comp, dagger_dagger, id_comp] at h
  exact h.symm

theorem dagger_injective : Function.Injective (fun f : Homₜ X Y => f†ₜ) := fun f g e => by
  simpa only [dagger_dagger] using congrArg (fun k => k†ₜ) e

@[simp] theorem dagger_inj {f g : Homₜ X Y} : f†ₜ = g†ₜ ↔ f = g :=
  dagger_injective.eq_iff

theorem dagger_eq_iff_eq_dagger {f : Homₜ X Y} {g : Homₜ Y X} : f†ₜ = g ↔ f = g†ₜ := by
  constructor <;> rintro rfl <;> simp only [dagger_dagger]

/-- `f` is an isometry: its dagger is a left inverse. -/
def IsIsometry (f : Homₜ X Y) : Prop :=
  f†ₜ ⊚ f = 𝟙ₜ X

theorem IsIsometry.dagger_comp_self {f : Homₜ X Y} (hf : IsIsometry f) : f†ₜ ⊚ f = 𝟙ₜ X :=
  hf

theorem isIsometry_id (X : Objₜ) : IsIsometry (𝟙ₜ X) := by
  rw [IsIsometry, dagger_id, id_comp]

theorem IsIsometry.comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : IsIsometry f) (hg : IsIsometry g) :
    IsIsometry (g ⊚ f) := by
  rw [IsIsometry, dagger_comp, comp_assoc, ← comp_assoc (h := g†ₜ) (g := g) (f := f),
    hg.dagger_comp_self, id_comp, hf.dagger_comp_self]

/-- `f` is unitary: its dagger is its inverse. -/
def IsUnitary (f : Homₜ X Y) : Prop :=
  f†ₜ ⊚ f = 𝟙ₜ X ∧ f ⊚ f†ₜ = 𝟙ₜ Y

theorem IsUnitary.dagger_comp_self {f : Homₜ X Y} (hf : IsUnitary f) : f†ₜ ⊚ f = 𝟙ₜ X :=
  hf.1

theorem IsUnitary.comp_dagger_self {f : Homₜ X Y} (hf : IsUnitary f) : f ⊚ f†ₜ = 𝟙ₜ Y :=
  hf.2

theorem IsUnitary.isIsometry {f : Homₜ X Y} (hf : IsUnitary f) : IsIsometry f :=
  hf.1

theorem isUnitary_iff_isIsometry {f : Homₜ X Y} : IsUnitary f ↔ IsIsometry f ∧ IsIsometry f†ₜ := by
  rw [IsUnitary, IsIsometry, IsIsometry, dagger_dagger]

theorem isUnitary_id (X : Objₜ) : IsUnitary (𝟙ₜ X) :=
  ⟨isIsometry_id X, by rw [dagger_id, id_comp]⟩

theorem IsUnitary.dagger {f : Homₜ X Y} (hf : IsUnitary f) : IsUnitary f†ₜ := by
  rw [IsUnitary, dagger_dagger]
  exact ⟨hf.2, hf.1⟩

theorem IsUnitary.comp {f : Homₜ X Y} {g : Homₜ Y Z} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (g ⊚ f) := by
  refine ⟨hf.isIsometry.comp hg.isIsometry, ?_⟩
  rw [dagger_comp, comp_assoc, ← comp_assoc (h := f) (g := f†ₜ) (f := g†ₜ), hf.comp_dagger_self,
    id_comp, hg.comp_dagger_self]

/-- `f` is self-adjoint: it is its own dagger. -/
def IsSelfAdjoint (f : Homₜ X X) : Prop :=
  f†ₜ = f

theorem IsSelfAdjoint.dagger_eq {f : Homₜ X X} (hf : IsSelfAdjoint f) : f†ₜ = f :=
  hf

theorem isSelfAdjoint_id (X : Objₜ) : IsSelfAdjoint (𝟙ₜ X) :=
  dagger_id X

theorem IsSelfAdjoint.dagger {f : Homₜ X X} (hf : IsSelfAdjoint f) : IsSelfAdjoint f†ₜ := by
  rw [IsSelfAdjoint, dagger_dagger, hf.dagger_eq]

theorem isSelfAdjoint_dagger_comp_self (f : Homₜ X Y) : IsSelfAdjoint (f†ₜ ⊚ f) := by
  rw [IsSelfAdjoint, dagger_comp, dagger_dagger]

theorem isSelfAdjoint_comp_dagger_self (f : Homₜ X Y) : IsSelfAdjoint (f ⊚ f†ₜ) := by
  rw [IsSelfAdjoint, dagger_comp, dagger_dagger]

/-- Conjugating a self-adjoint morphism by any morphism keeps it self-adjoint. -/
theorem IsSelfAdjoint.conj {a : Homₜ X X} (ha : IsSelfAdjoint a) (f : Homₜ X Y) :
    IsSelfAdjoint (f ⊚ a ⊚ f†ₜ) := by
  rw [IsSelfAdjoint, dagger_comp, dagger_comp, dagger_dagger, ha.dagger_eq, comp_assoc]

/-- `f` is normal: it commutes with its dagger. -/
def IsNormal (f : Homₜ X X) : Prop :=
  f†ₜ ⊚ f = f ⊚ f†ₜ

theorem IsSelfAdjoint.isNormal {f : Homₜ X X} (hf : IsSelfAdjoint f) : IsNormal f := by
  rw [IsNormal, hf.dagger_eq]

theorem IsUnitary.isNormal {f : Homₜ X X} (hf : IsUnitary f) : IsNormal f := by
  rw [IsNormal, hf.dagger_comp_self, hf.comp_dagger_self]

/-- The endomorphisms of `X`, a monoid under composition: `g * f` is `g ⊚ f`. -/
def End (X : Objₜ) : Type :=
  Homₜ X X

noncomputable instance (X : Objₜ) : Monoid (End X) where
  mul g f := g ⊚ f
  mul_assoc h g f := comp_assoc (h := h) (g := g) (f := f)
  one := 𝟙ₜ X
  one_mul f := id_comp (f := f)
  mul_one f := comp_id (f := f)

theorem End.mul_def (g f : End X) : g * f = g ⊚ f :=
  rfl

theorem End.one_def : (1 : End X) = 𝟙ₜ X :=
  rfl

/-- The endomorphisms with the dagger as `star`. A definition, not an instance, like `toCategory`
in the template `Category`. -/
@[instance_reducible] noncomputable def toStarMul (X : Objₜ) : StarMul (End X) where
  star f := f†ₜ
  star_involutive f := dagger_dagger (f := f)
  star_mul g f := dagger_comp (g := g) (f := f)

section

attribute [local instance] toStarMul

theorem End.star_def (f : End X) : star f = f†ₜ :=
  rfl

theorem isSelfAdjoint_iff {f : End X} : IsSelfAdjoint f ↔ _root_.IsSelfAdjoint f :=
  Iff.rfl

theorem isNormal_iff {f : End X} : IsNormal f ↔ IsStarNormal f :=
  ⟨fun h => ⟨h⟩, fun h => h.star_comm_self⟩

end

/-! ## Signature: pairing -/

/-- The elements of an object (the vectors of a space, the torsion points of a curve). -/
axiom TEl : Objₜ → Type
/-- The elements of an object form an abelian group. -/
axiom instAddCommGroup (X : Objₜ) : AddCommGroup (TEl X)

noncomputable instance (X : Objₜ) : AddCommGroup (TEl X) := instAddCommGroup X

/-- The scalars, where the pairing takes its values. -/
axiom TScalar : Type
/-- The scalars form a commutative ring. -/
axiom instCommRing : CommRing TScalar

noncomputable instance : CommRing TScalar := instCommRing

/-- A morphism applied to an element. -/
axiom tapply {X Y : Objₜ} : Homₜ X Y → TEl X → TEl Y
/-- The pairing of two elements of an object. -/
axiom tpair {X : Objₜ} : TEl X → TEl X → TScalar

local notation "Elₜ" => TEl
local notation "Scalarₜ" => TScalar
local notation "apₜ" => tapply
local notation "⟪" x ", " y "⟫ₜ" => tpair x y

/-! ## Axioms: application -/

/-- A composite is applied one morphism after the other. -/
@[simp] axiom comp_apply {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) (x : Elₜ X) :
    apₜ (g ⊚ f) x = apₜ g (apₜ f x)

/-- The identity is applied as the identity. -/
@[simp] axiom id_apply {X : Objₜ} (x : Elₜ X) : apₜ (𝟙ₜ X) x = x

/-- Morphisms that agree on every element are equal. -/
axiom hom_ext {X Y : Objₜ} {f g : Homₜ X Y} : (∀ x, apₜ f x = apₜ g x) → f = g

/-! ## Derived: application -/

/-- `g` is adjoint to `f` across the pairing: `⟪f x, y⟫ = ⟪x, g y⟫`. -/
def IsAdjointPair (f : Homₜ X Y) (g : Homₜ Y X) : Prop :=
  ∀ x y, ⟪apₜ f x, y⟫ₜ = ⟪x, apₜ g y⟫ₜ

theorem isAdjointPair_id (X : Objₜ) : IsAdjointPair (𝟙ₜ X) (𝟙ₜ X) := fun x y => by
  rw [id_apply, id_apply]

theorem IsAdjointPair.comp {f : Homₜ X Y} {f' : Homₜ Y X} {g : Homₜ Y Z} {g' : Homₜ Z Y}
    (hf : IsAdjointPair f f') (hg : IsAdjointPair g g') : IsAdjointPair (g ⊚ f) (f' ⊚ g') :=
  fun x z => by rw [comp_apply, comp_apply, hg, hf]

/-! ## Axioms: biadditivity -/

axiom pair_add_left {X : Objₜ} (x x' y : Elₜ X) : ⟪x + x', y⟫ₜ = ⟪x, y⟫ₜ + ⟪x', y⟫ₜ

axiom pair_add_right {X : Objₜ} (x y y' : Elₜ X) : ⟪x, y + y'⟫ₜ = ⟪x, y⟫ₜ + ⟪x, y'⟫ₜ

/-! ## Derived: biadditivity -/

/-- The pairing with `y` on the right, as an additive map. -/
noncomputable def pairLeft (y : Elₜ X) : Elₜ X →+ Scalarₜ :=
  AddMonoidHom.mk' (fun x => ⟪x, y⟫ₜ) fun x x' => pair_add_left (x := x) (x' := x') (y := y)

/-- The pairing with `x` on the left, as an additive map. -/
noncomputable def pairRight (x : Elₜ X) : Elₜ X →+ Scalarₜ :=
  AddMonoidHom.mk' (fun y => ⟪x, y⟫ₜ) fun y y' => pair_add_right (x := x) (y := y) (y' := y')

@[simp] theorem pairLeft_apply (x y : Elₜ X) : pairLeft y x = ⟪x, y⟫ₜ :=
  rfl

@[simp] theorem pairRight_apply (x y : Elₜ X) : pairRight x y = ⟪x, y⟫ₜ :=
  rfl

@[simp] theorem pair_zero_left (y : Elₜ X) : ⟪0, y⟫ₜ = 0 :=
  (pairLeft y).map_zero

@[simp] theorem pair_zero_right (x : Elₜ X) : ⟪x, 0⟫ₜ = 0 :=
  (pairRight x).map_zero

@[simp] theorem pair_neg_left (x y : Elₜ X) : ⟪-x, y⟫ₜ = -⟪x, y⟫ₜ :=
  (pairLeft y).map_neg x

@[simp] theorem pair_neg_right (x y : Elₜ X) : ⟪x, -y⟫ₜ = -⟪x, y⟫ₜ :=
  (pairRight x).map_neg y

theorem pair_sub_left (x x' y : Elₜ X) : ⟪x - x', y⟫ₜ = ⟪x, y⟫ₜ - ⟪x', y⟫ₜ :=
  (pairLeft y).map_sub x x'

theorem pair_sub_right (x y y' : Elₜ X) : ⟪x, y - y'⟫ₜ = ⟪x, y⟫ₜ - ⟪x, y'⟫ₜ :=
  (pairRight x).map_sub y y'

theorem pair_nsmul_left (n : ℕ) (x y : Elₜ X) : ⟪n • x, y⟫ₜ = n • ⟪x, y⟫ₜ :=
  map_nsmul (pairLeft y) n x

theorem pair_nsmul_right (n : ℕ) (x y : Elₜ X) : ⟪x, n • y⟫ₜ = n • ⟪x, y⟫ₜ :=
  map_nsmul (pairRight x) n y

theorem pair_zsmul_left (n : ℤ) (x y : Elₜ X) : ⟪n • x, y⟫ₜ = n • ⟪x, y⟫ₜ :=
  map_zsmul (pairLeft y) n x

theorem pair_zsmul_right (n : ℤ) (x y : Elₜ X) : ⟪x, n • y⟫ₜ = n • ⟪x, y⟫ₜ :=
  map_zsmul (pairRight x) n y

theorem pair_sum_left {ι : Type*} (s : Finset ι) (x : ι → Elₜ X) (y : Elₜ X) :
    ⟪∑ i ∈ s, x i, y⟫ₜ = ∑ i ∈ s, ⟪x i, y⟫ₜ :=
  map_sum (pairLeft y) x s

theorem pair_sum_right {ι : Type*} (s : Finset ι) (x : Elₜ X) (y : ι → Elₜ X) :
    ⟪x, ∑ i ∈ s, y i⟫ₜ = ∑ i ∈ s, ⟪x, y i⟫ₜ :=
  map_sum (pairRight x) y s

/-- The elements orthogonal to a set, on the right: the `y` with `⟪x, y⟫ = 0` for `x ∈ S`. -/
def orth (S : Set (Elₜ X)) : AddSubgroup (Elₜ X) where
  carrier := {y | ∀ x ∈ S, ⟪x, y⟫ₜ = 0}
  add_mem' hy hy' x hx := by rw [pair_add_right, hy x hx, hy' x hx, add_zero]
  zero_mem' x _ := pair_zero_right x
  neg_mem' hy x hx := by rw [pair_neg_right, hy x hx, neg_zero]

theorem mem_orth {S : Set (Elₜ X)} {y : Elₜ X} : y ∈ orth S ↔ ∀ x ∈ S, ⟪x, y⟫ₜ = 0 :=
  Iff.rfl

theorem orth_antitone {S T : Set (Elₜ X)} (h : S ⊆ T) : orth T ≤ orth S :=
  fun _ hy x hx => hy x (h hx)

/-- Across an adjoint pair, the orthogonal of an image is the preimage of the orthogonal. -/
theorem IsAdjointPair.mem_orth_image {f : Homₜ X Y} {g : Homₜ Y X} (h : IsAdjointPair f g)
    {S : Set (Elₜ X)} {y : Elₜ Y} : y ∈ orth (apₜ f '' S) ↔ apₜ g y ∈ orth S := by
  constructor
  · intro hy x hx
    rw [← h]
    exact hy _ ⟨x, hx, rfl⟩
  · rintro hy _ ⟨x, hx, rfl⟩
    rw [h]
    exact hy x hx

/-- The Gram matrix of a family of elements. -/
noncomputable def gram {ι : Type*} (v : ι → Elₜ X) : Matrix ι ι Scalarₜ :=
  Matrix.of fun i j => ⟪v i, v j⟫ₜ

@[simp] theorem gram_apply {ι : Type*} (v : ι → Elₜ X) (i j : ι) : gram v i j = ⟪v i, v j⟫ₜ :=
  rfl

/-! ## Signature: linearity -/

/-- The elements of an object form a module over the scalars. -/
axiom instModule (X : Objₜ) : Module Scalarₜ (Elₜ X)

noncomputable instance (X : Objₜ) : Module Scalarₜ (Elₜ X) := instModule X

/-! ## Axioms: linearity -/

axiom pair_smul_left {X : Objₜ} (c : Scalarₜ) (x y : Elₜ X) : ⟪c • x, y⟫ₜ = c * ⟪x, y⟫ₜ

axiom pair_smul_right {X : Objₜ} (c : Scalarₜ) (x y : Elₜ X) : ⟪x, c • y⟫ₜ = c * ⟪x, y⟫ₜ

/-! ## Derived: linearity -/

/-- The pairing as a bilinear form. -/
noncomputable def toBilinForm (X : Objₜ) : LinearMap.BilinForm Scalarₜ (Elₜ X) :=
  LinearMap.mk₂ Scalarₜ (fun x y => ⟪x, y⟫ₜ)
    (fun x x' y => pair_add_left (x := x) (x' := x') (y := y))
    (fun c x y => pair_smul_left (c := c) (x := x) (y := y))
    (fun x y y' => pair_add_right (x := x) (y := y) (y' := y'))
    (fun c x y => pair_smul_right (c := c) (x := x) (y := y))

@[simp] theorem toBilinForm_apply (x y : Elₜ X) : toBilinForm X x y = ⟪x, y⟫ₜ :=
  rfl

/-! ## Axioms: nondegeneracy -/

/-- Only `0` pairs to `0` with every element, on the left. -/
axiom separatingLeft {X : Objₜ} {x : Elₜ X} : (∀ y, ⟪x, y⟫ₜ = 0) → x = 0

/-- Only `0` pairs to `0` with every element, on the right. -/
axiom separatingRight {X : Objₜ} {y : Elₜ X} : (∀ x, ⟪x, y⟫ₜ = 0) → y = 0

/-! ## Derived: nondegeneracy -/

/-- Elements with the same pairings on the left are equal. -/
theorem ext_pair_left {y y' : Elₜ X} (h : ∀ x, ⟪x, y⟫ₜ = ⟪x, y'⟫ₜ) : y = y' :=
  sub_eq_zero.mp (separatingRight fun x => by rw [pair_sub_right, h, sub_self])

/-- Elements with the same pairings on the right are equal. -/
theorem ext_pair_right {x x' : Elₜ X} (h : ∀ y, ⟪x, y⟫ₜ = ⟪x', y⟫ₜ) : x = x' :=
  sub_eq_zero.mp (separatingLeft fun y => by rw [pair_sub_left, h, sub_self])

theorem orth_univ : orth (Set.univ : Set (Elₜ X)) = ⊥ :=
  (AddSubgroup.eq_bot_iff_forall _).mpr fun _ hy => separatingRight fun x => hy x trivial

/-- Adjoints are unique. -/
theorem IsAdjointPair.unique {f : Homₜ X Y} {g g' : Homₜ Y X} (h : IsAdjointPair f g)
    (h' : IsAdjointPair f g') : g = g' :=
  hom_ext fun y => ext_pair_left fun x => by rw [← h, h']

/-- A morphism is determined by an adjoint. -/
theorem IsAdjointPair.unique_left {f f' : Homₜ X Y} {g : Homₜ Y X} (h : IsAdjointPair f g)
    (h' : IsAdjointPair f' g) : f = f' :=
  hom_ext fun x => ext_pair_right fun y => by rw [h, h']

theorem toBilinForm_nondegenerate (X : Objₜ) : LinearMap.Nondegenerate (toBilinForm X) :=
  ⟨fun _ hx => separatingLeft hx, fun _ hy => separatingRight hy⟩

/-! ## Axioms: adjoints -/

/-- The dagger is adjoint across the pairing. -/
axiom pair_adjoint {X Y : Objₜ} (f : Homₜ X Y) (x : Elₜ X) (y : Elₜ Y) :
    ⟪apₜ f x, y⟫ₜ = ⟪x, apₜ f†ₜ y⟫ₜ

/-! ## Derived: adjoints -/

theorem isAdjointPair_dagger (f : Homₜ X Y) : IsAdjointPair f f†ₜ :=
  fun x y => pair_adjoint (f := f) (x := x) (y := y)

/-- An adjoint is the dagger. -/
theorem dagger_eq_of_isAdjointPair {f : Homₜ X Y} {g : Homₜ Y X} (h : IsAdjointPair f g) :
    f†ₜ = g :=
  (isAdjointPair_dagger f).unique h

theorem isAdjointPair_iff {f : Homₜ X Y} {g : Homₜ Y X} : IsAdjointPair f g ↔ f†ₜ = g :=
  ⟨dagger_eq_of_isAdjointPair, fun h => h ▸ isAdjointPair_dagger f⟩

/-- The adjoint reverses composition: the dagger axiom `dagger_comp`, from the pairing. -/
theorem adjoint_comp (g : Homₜ Y Z) (f : Homₜ X Y) : (g ⊚ f)†ₜ = f†ₜ ⊚ g†ₜ :=
  dagger_eq_of_isAdjointPair ((isAdjointPair_dagger f).comp (isAdjointPair_dagger g))

/-- The adjoint of the identity, from the pairing. -/
theorem adjoint_id (X : Objₜ) : (𝟙ₜ X)†ₜ = 𝟙ₜ X :=
  dagger_eq_of_isAdjointPair (isAdjointPair_id X)

theorem isSelfAdjoint_iff_pair {f : Homₜ X X} :
    IsSelfAdjoint f ↔ ∀ x y, ⟪apₜ f x, y⟫ₜ = ⟪x, apₜ f y⟫ₜ :=
  isAdjointPair_iff.symm

/-- A morphism with an adjoint is additive. -/
theorem apply_add (f : Homₜ X Y) (x x' : Elₜ X) : apₜ f (x + x') = apₜ f x + apₜ f x' :=
  ext_pair_right fun y => by
    rw [pair_adjoint, pair_add_left, pair_add_left, pair_adjoint, pair_adjoint]

/-- A morphism with an adjoint, as an additive map. -/
noncomputable def toAddMonoidHom (f : Homₜ X Y) : Elₜ X →+ Elₜ Y :=
  AddMonoidHom.mk' (apₜ f) (apply_add f)

@[simp] theorem toAddMonoidHom_apply (f : Homₜ X Y) (x : Elₜ X) : toAddMonoidHom f x = apₜ f x :=
  rfl

@[simp] theorem apply_zero (f : Homₜ X Y) : apₜ f 0 = 0 :=
  (toAddMonoidHom f).map_zero

/-- The kernel of the adjoint is the orthogonal of the range. -/
theorem dagger_apply_eq_zero_iff {f : Homₜ X Y} {y : Elₜ Y} :
    apₜ f†ₜ y = 0 ↔ y ∈ orth (Set.range (apₜ f)) := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    rw [pair_adjoint, h, pair_zero_right]
  · intro h
    exact separatingRight fun x => by
      rw [← pair_adjoint]
      exact h _ ⟨x, rfl⟩

/-- An isometry preserves the pairing. -/
theorem IsIsometry.pair_apply_apply {f : Homₜ X Y} (hf : IsIsometry f) (x x' : Elₜ X) :
    ⟪apₜ f x, apₜ f x'⟫ₜ = ⟪x, x'⟫ₜ := by
  rw [pair_adjoint, ← comp_apply, hf.dagger_comp_self, id_apply]

/-- A morphism that preserves the pairing is an isometry. -/
theorem isIsometry_iff_pair {f : Homₜ X Y} :
    IsIsometry f ↔ ∀ x x', ⟪apₜ f x, apₜ f x'⟫ₜ = ⟪x, x'⟫ₜ := by
  refine ⟨fun hf => hf.pair_apply_apply, fun h => hom_ext fun x' => ext_pair_left fun x => ?_⟩
  rw [comp_apply, ← pair_adjoint, h, id_apply]

theorem IsIsometry.gram_comp {f : Homₜ X Y} (hf : IsIsometry f) {ι : Type*} (v : ι → Elₜ X) :
    gram (fun i => apₜ f (v i)) = gram v :=
  Matrix.ext fun i j => hf.pair_apply_apply (v i) (v j)

/-! ## Derived: linearity, with adjoints -/

/-- A morphism with an adjoint is linear. -/
theorem apply_smul (f : Homₜ X Y) (c : Scalarₜ) (x : Elₜ X) : apₜ f (c • x) = c • apₜ f x :=
  ext_pair_right fun y => by
    rw [pair_adjoint, pair_smul_left, pair_smul_left, pair_adjoint]

/-- A morphism with an adjoint, as a linear map. -/
noncomputable def toLinearMap (f : Homₜ X Y) : Elₜ X →ₗ[Scalarₜ] Elₜ Y where
  toFun := apₜ f
  map_add' := apply_add f
  map_smul' := apply_smul f

@[simp] theorem toLinearMap_apply (f : Homₜ X Y) (x : Elₜ X) : toLinearMap f x = apₜ f x :=
  rfl

theorem isAdjointPair_toLinearMap (f : Homₜ X Y) :
    LinearMap.IsAdjointPair (toBilinForm X) (toBilinForm Y) (toLinearMap f) (toLinearMap f†ₜ) :=
  fun x y => pair_adjoint (f := f) (x := x) (y := y)

/-! ## Axioms: symmetry -/

axiom pair_comm {X : Objₜ} (x y : Elₜ X) : ⟪x, y⟫ₜ = ⟪y, x⟫ₜ

/-! ## Derived: symmetry -/

theorem IsAdjointPair.symm {f : Homₜ X Y} {g : Homₜ Y X} (h : IsAdjointPair f g) :
    IsAdjointPair g f := fun y x => by
  rw [pair_comm (x := apₜ g y) (y := x), ← h, pair_comm (x := apₜ f x) (y := y)]

/-- The adjoint on the left. -/
theorem pair_adjoint_left (f : Homₜ X Y) (y : Elₜ Y) (x : Elₜ X) :
    ⟪apₜ f†ₜ y, x⟫ₜ = ⟪y, apₜ f x⟫ₜ :=
  (isAdjointPair_dagger f).symm y x

/-- The adjoint is involutive: the dagger axiom `dagger_dagger`, from the pairing. -/
theorem adjoint_adjoint (f : Homₜ X Y) : f†ₜ†ₜ = f :=
  dagger_eq_of_isAdjointPair (isAdjointPair_dagger f).symm

theorem mem_orth_singleton_comm {x y : Elₜ X} : y ∈ orth {x} ↔ x ∈ orth {y} := by
  simp only [mem_orth, Set.mem_singleton_iff, forall_eq, pair_comm (x := x) (y := y)]

theorem subset_orth_orth (S : Set (Elₜ X)) : S ⊆ orth (orth S : Set (Elₜ X)) :=
  fun x hx y hy => by rw [pair_comm (x := y) (y := x)]; exact hy x hx

theorem toBilinForm_isSymm (X : Objₜ) : LinearMap.IsSymm (toBilinForm X) :=
  ⟨fun x y => pair_comm (x := x) (y := y)⟩

theorem gram_transpose {ι : Type*} (v : ι → Elₜ X) : (gram v).transpose = gram v :=
  Matrix.ext fun i j => pair_comm (x := v j) (y := v i)

/-! ## Axioms: alternation -/

@[simp] axiom pair_self {X : Objₜ} (x : Elₜ X) : ⟪x, x⟫ₜ = 0

/-! ## Derived: alternation -/

/-- An alternating pairing is antisymmetric. -/
theorem pair_swap (x y : Elₜ X) : ⟪y, x⟫ₜ = -⟪x, y⟫ₜ := by
  have h := pair_self (x := x + y)
  rw [pair_add_left, pair_add_right, pair_add_right, pair_self, pair_self, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

theorem IsAdjointPair.symm_of_alt {f : Homₜ X Y} {g : Homₜ Y X} (h : IsAdjointPair f g) :
    IsAdjointPair g f := fun y x => by
  rw [pair_swap (x := x) (y := apₜ g y), ← h, pair_swap (x := y) (y := apₜ f x), neg_neg]

/-- The adjoint of an alternating pairing is involutive. -/
theorem adjoint_adjoint_of_alt (f : Homₜ X Y) : f†ₜ†ₜ = f :=
  dagger_eq_of_isAdjointPair (isAdjointPair_dagger f).symm_of_alt

theorem toBilinForm_isAlt (X : Objₜ) : LinearMap.IsAlt (toBilinForm X) :=
  fun x => pair_self (x := x)

theorem gram_transpose_of_alt {ι : Type*} (v : ι → Elₜ X) : (gram v).transpose = -gram v :=
  Matrix.ext fun i j => pair_swap (x := v i) (y := v j)

end StructureTemplate.Pairing
