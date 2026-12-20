import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Example: the pairing template instantiated for `LinearMap.adjoint`

Generated from `StructureTemplates/Pairing.lean`: the objects are finite-dimensional real inner
product spaces (bundled, so that every object carries its instances), the morphisms are linear
maps, the dagger is `LinearMap.adjoint`, the elements of an object are its vectors, the scalars are
`ℝ` and the pairing is the inner product. The axioms are Mathlib's lemmas (`LinearMap.adjoint_comp`,
`inner_add_left`, `real_inner_comm`, `LinearMap.adjoint_inner_right`, …), the signature axioms of
the instances are dropped (Mathlib has them), and so is the alternation block, which an inner
product does not satisfy. Every other line is the template's, unchanged.
-/

namespace StructureTemplate.Examples.InnerProductAdjoint

/-- The objects: finite-dimensional real inner product spaces, bundled. -/
structure Obj where
  /-- The underlying type. -/
  carrier : Type
  [instNormedAddCommGroup : NormedAddCommGroup carrier]
  [instInnerProductSpace : InnerProductSpace ℝ carrier]
  [instFiniteDimensional : FiniteDimensional ℝ carrier]

attribute [instance] Obj.instNormedAddCommGroup Obj.instInnerProductSpace
  Obj.instFiniteDimensional

instance : CoeSort Obj Type := ⟨Obj.carrier⟩

/-! ## Signature -/

local notation "Objₜ" => Obj
local notation "Homₜ " X:max Y:max => (X →ₗ[ℝ] Y)
local notation:80 g:81 " ⊚ " f:80 => g ∘ₗ f
local notation:max "𝟙ₜ " X:max => (LinearMap.id : Homₜ X X)

/-! ## Axioms: category -/

/-- Composition is associative. -/
theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  LinearMap.comp_assoc f g h

/-- The identity is a unit on the left. -/
@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  LinearMap.id_comp f

/-- The identity is a unit on the right. -/
@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  LinearMap.comp_id f

/-! ## Signature: dagger -/

local postfix:max "†ₜ" => LinearMap.adjoint

/-! ## Axioms: dagger -/

/-- The dagger is involutive. -/
@[simp] theorem dagger_dagger {X Y : Objₜ} (f : Homₜ X Y) : f†ₜ†ₜ = f :=
  LinearMap.adjoint_adjoint f

/-- The dagger reverses composition. -/
@[simp] theorem dagger_comp {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) :
    (g ⊚ f)†ₜ = f†ₜ ⊚ g†ₜ :=
  LinearMap.adjoint_comp g f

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

local notation "Elₜ" => Obj.carrier
local notation "Scalarₜ" => ℝ
local notation:max "apₜ " f:max => (⇑f)
local notation "⟪" x ", " y "⟫ₜ" => inner ℝ x y

/-! ## Axioms: application -/

/-- A composite is applied one morphism after the other. -/
@[simp] theorem comp_apply {X Y Z : Objₜ} (g : Homₜ Y Z) (f : Homₜ X Y) (x : Elₜ X) :
    apₜ (g ⊚ f) x = apₜ g (apₜ f x) :=
  LinearMap.comp_apply g f x

/-- The identity is applied as the identity. -/
@[simp] theorem id_apply {X : Objₜ} (x : Elₜ X) : apₜ (𝟙ₜ X) x = x :=
  LinearMap.id_apply x

/-- Morphisms that agree on every element are equal. -/
theorem hom_ext {X Y : Objₜ} {f g : Homₜ X Y} : (∀ x, apₜ f x = apₜ g x) → f = g :=
  LinearMap.ext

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

theorem pair_add_left {X : Objₜ} (x x' y : Elₜ X) : ⟪x + x', y⟫ₜ = ⟪x, y⟫ₜ + ⟪x', y⟫ₜ :=
  inner_add_left x x' y

theorem pair_add_right {X : Objₜ} (x y y' : Elₜ X) : ⟪x, y + y'⟫ₜ = ⟪x, y⟫ₜ + ⟪x, y'⟫ₜ :=
  inner_add_right x y y'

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

/-! ## Axioms: linearity -/

theorem pair_smul_left {X : Objₜ} (c : Scalarₜ) (x y : Elₜ X) : ⟪c • x, y⟫ₜ = c * ⟪x, y⟫ₜ :=
  real_inner_smul_left x y c

theorem pair_smul_right {X : Objₜ} (c : Scalarₜ) (x y : Elₜ X) : ⟪x, c • y⟫ₜ = c * ⟪x, y⟫ₜ :=
  real_inner_smul_right x y c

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
theorem separatingLeft {X : Objₜ} {x : Elₜ X} : (∀ y, ⟪x, y⟫ₜ = 0) → x = 0 :=
  fun h => inner_self_eq_zero.mp (h x)

/-- Only `0` pairs to `0` with every element, on the right. -/
theorem separatingRight {X : Objₜ} {y : Elₜ X} : (∀ x, ⟪x, y⟫ₜ = 0) → y = 0 :=
  fun h => inner_self_eq_zero.mp (h y)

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
theorem pair_adjoint {X Y : Objₜ} (f : Homₜ X Y) (x : Elₜ X) (y : Elₜ Y) :
    ⟪apₜ f x, y⟫ₜ = ⟪x, apₜ f†ₜ y⟫ₜ :=
  (LinearMap.adjoint_inner_right f x y).symm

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

theorem pair_comm {X : Objₜ} (x y : Elₜ X) : ⟪x, y⟫ₜ = ⟪y, x⟫ₜ :=
  real_inner_comm y x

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

end StructureTemplate.Examples.InnerProductAdjoint
