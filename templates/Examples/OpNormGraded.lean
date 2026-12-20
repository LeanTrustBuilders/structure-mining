import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.CategoryTheory.Category.Basic

/-!
# Example: the graded template instantiated for the operator norm

Generated from `StructureTemplates/Graded.lean`: the objects are real normed spaces (bundled, so
that every object carries its instances), the morphisms are continuous linear maps, `Gradedₜ K f` is
`LipschitzWith K f`, and the best grade is the operator norm `‖f‖₊`. The axioms are Mathlib's lemmas
(`LipschitzWith.comp`, `LipschitzWith.weaken`, `ContinuousLinearMap.lipschitzWith`,
`ContinuousLinearMap.opNNNorm_le_of_lipschitzWith`), and every other line is the template's,
unchanged. Two notations point at definitions (`Lipschitz`, `opNNNorm`) rather than at
`LipschitzWith K ⇑f` and `‖f‖₊`: the template's endomorphisms `End X` are a type synonym, on which
the coercion to functions and the norm are not found by instance search, while unification sees
through it.
-/

namespace StructureTemplate.Examples.OpNormGraded

open NNReal

/-- The objects: real normed spaces, bundled. -/
structure Obj where
  /-- The underlying type. -/
  carrier : Type
  [instNormedAddCommGroup : NormedAddCommGroup carrier]
  [instNormedSpace : NormedSpace ℝ carrier]

attribute [instance] Obj.instNormedAddCommGroup Obj.instNormedSpace

instance : CoeSort Obj Type := ⟨Obj.carrier⟩

/-- `f` is `K`-Lipschitz. -/
def Lipschitz {X Y : Obj} (K : ℝ≥0) (f : X →L[ℝ] Y) : Prop :=
  LipschitzWith K f

/-- The operator norm. -/
noncomputable def opNNNorm {X Y : Obj} (f : X →L[ℝ] Y) : ℝ≥0 :=
  ‖f‖₊

/-! ## Signature -/

local notation "Objₜ" => Obj
local notation "Homₜ " X:max Y:max => (X →L[ℝ] Y)
local notation:80 g:81 " ⊚ " f:80 => g ∘L f
local notation:max "𝟙ₜ " X:max => (ContinuousLinearMap.id ℝ X)
local notation "Gradeₜ" => ℝ≥0
local notation "Gradedₜ" => Lipschitz

/-! ## Axioms: category -/

/-- Composition is associative. -/
theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  ContinuousLinearMap.comp_assoc h g f

/-- The identity is a unit on the left. -/
@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  ContinuousLinearMap.id_comp f

/-- The identity is a unit on the right. -/
@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  ContinuousLinearMap.comp_id f

/-! ## Axioms: grading -/

/-- Grades multiply along composition. -/
theorem graded_comp {X Y Z : Objₜ} {K₁ K₂ : Gradeₜ} {g : Homₜ Y Z} {f : Homₜ X Y} :
    Gradedₜ K₁ g → Gradedₜ K₂ f → Gradedₜ (K₁ * K₂) (g ⊚ f) := fun hg hf => by
  rw [Lipschitz, ContinuousLinearMap.coe_comp]
  exact LipschitzWith.comp hg hf

/-- The identity has grade `1`. -/
theorem graded_id {X : Objₜ} : Gradedₜ 1 (𝟙ₜ X) :=
  LipschitzWith.id

variable {W X Y Z : Objₜ} {K K' K₁ K₂ : Gradeₜ}

/-! ## Derived: grading -/

/-- Morphisms of grade `1` compose to a morphism of grade `1`. -/
theorem graded_comp_one {g : Homₜ Y Z} {f : Homₜ X Y} :
    Gradedₜ 1 g → Gradedₜ 1 f → Gradedₜ 1 (g ⊚ f) :=
  fun hg hf => mul_one (1 : Gradeₜ) ▸ graded_comp hg hf

/-- The iterates of an endomorphism: `iter f n` is `f` composed `n` times with itself. -/
noncomputable def iter (f : Homₜ X X) : ℕ → Homₜ X X
  | 0 => 𝟙ₜ X
  | n + 1 => iter f n ⊚ f

@[simp] theorem iter_zero (f : Homₜ X X) : iter f 0 = 𝟙ₜ X :=
  rfl

theorem iter_succ (f : Homₜ X X) (n : ℕ) : iter f (n + 1) = iter f n ⊚ f :=
  rfl

/-- The iterates of a morphism of grade `K` have the grades `K ^ n`. -/
theorem graded_iter {f : Homₜ X X} (hf : Gradedₜ K f) : ∀ n : ℕ, Gradedₜ (K ^ n) (iter f n)
  | 0 => by
    rw [pow_zero]
    exact graded_id
  | n + 1 => by
    rw [pow_succ]
    exact graded_comp (graded_iter hf n) hf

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

theorem graded_mul {g f : End X} (hg : Gradedₜ K₁ g) (hf : Gradedₜ K₂ f) :
    Gradedₜ (K₁ * K₂) (g * f) :=
  graded_comp hg hf

theorem graded_one : Gradedₜ 1 (1 : End X) :=
  graded_id

/-- The powers of an endomorphism of grade `K` have the grades `K ^ n`. -/
theorem graded_pow {f : End X} (hf : Gradedₜ K f) : ∀ n : ℕ, Gradedₜ (K ^ n) (f ^ n)
  | 0 => by
    rw [pow_zero, pow_zero]
    exact graded_one
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact graded_mul (graded_pow hf n) hf

/-- A product of endomorphisms has the product of their grades. -/
theorem graded_list_prod {ι : Type*} (f : ι → End X) (K : ι → Gradeₜ)
    (h : ∀ i, Gradedₜ (K i) (f i)) : ∀ l : List ι, Gradedₜ (l.map K).prod (l.map f).prod
  | [] => by
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil]
    exact graded_one
  | i :: l => by
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact graded_mul (h i) (graded_list_prod f K h l)

/-- The pairs of a grade and an endomorphism of `X` of that grade: a submonoid of
`Gradeₜ × End X`. -/
def gradedEnd (X : Objₜ) : Submonoid (Gradeₜ × End X) where
  carrier := {p | Gradedₜ p.1 p.2}
  mul_mem' hp hq := graded_mul hp hq
  one_mem' := graded_one

theorem mem_gradedEnd {p : Gradeₜ × End X} : p ∈ gradedEnd X ↔ Gradedₜ p.1 p.2 :=
  Iff.rfl

/-- The grades of the endomorphisms of `X` (the constants `K` for which some endomorphism of `X`
is `K`-Lipschitz): a submonoid of the grades. -/
def grades (X : Objₜ) : Submonoid Gradeₜ where
  carrier := {K | ∃ f : End X, Gradedₜ K f}
  mul_mem' := fun ⟨g, hg⟩ ⟨f, hf⟩ => ⟨g * f, graded_mul hg hf⟩
  one_mem' := ⟨1, graded_one⟩

theorem mem_grades : K ∈ grades X ↔ ∃ f : End X, Gradedₜ K f :=
  Iff.rfl

/-- The endomorphisms of `X` that have a grade (the Lipschitz endomorphisms): a submonoid. -/
def hasGrade (X : Objₜ) : Submonoid (End X) where
  carrier := {f | ∃ K, Gradedₜ K f}
  mul_mem' := fun ⟨K₁, hg⟩ ⟨K₂, hf⟩ => ⟨K₁ * K₂, graded_mul hg hf⟩
  one_mem' := ⟨1, graded_one⟩

theorem mem_hasGrade {f : End X} : f ∈ hasGrade X ↔ ∃ K, Gradedₜ K f :=
  Iff.rfl

/-- The endomorphisms of `X` of grade `1` (the non-expanding endomorphisms): a submonoid. -/
def gradeOne (X : Objₜ) : Submonoid (End X) where
  carrier := {f | Gradedₜ 1 f}
  mul_mem' hg hf := graded_comp_one hg hf
  one_mem' := graded_one

theorem mem_gradeOne {f : End X} : f ∈ gradeOne X ↔ Gradedₜ 1 f :=
  Iff.rfl

/-- The category of the morphisms of grade `1` (non-expanding maps, for Lipschitz maps). A
definition, not an instance: the objects may carry other categories. (`noncomputable` because the
template's operations are axioms; a family whose operations compute drops it.) -/
@[instance_reducible] noncomputable def gradeOneCategory : CategoryTheory.Category Objₜ where
  Hom X Y := {f : Homₜ X Y // Gradedₜ 1 f}
  id X := ⟨𝟙ₜ X, graded_id⟩
  comp f g := ⟨g.val ⊚ f.val, graded_comp_one g.property f.property⟩
  id_comp f := Subtype.ext (comp_id (f := f.val))
  comp_id f := Subtype.ext (id_comp (f := f.val))
  assoc f g h := Subtype.ext (comp_assoc (h := h.val) (g := g.val) (f := f.val)).symm

/-! ## Axioms: order -/

/-- A grade can be raised. -/
theorem graded_mono {X Y : Objₜ} {K K' : Gradeₜ} {f : Homₜ X Y} :
    K ≤ K' → Gradedₜ K f → Gradedₜ K' f :=
  fun h hf => LipschitzWith.weaken hf h

/-! ## Derived: order -/

theorem graded_comp_of_le {g : Homₜ Y Z} {f : Homₜ X Y} (h : K₁ * K₂ ≤ K) :
    Gradedₜ K₁ g → Gradedₜ K₂ f → Gradedₜ K (g ⊚ f) :=
  fun hg hf => graded_mono h (graded_comp hg hf)

theorem graded_id_of_one_le (h : 1 ≤ K) : Gradedₜ K (𝟙ₜ X) :=
  graded_mono h graded_id

theorem graded_iter_of_le {f : Homₜ X X} (hf : Gradedₜ K f) {n : ℕ} (h : K ^ n ≤ K') :
    Gradedₜ K' (iter f n) :=
  graded_mono h (graded_iter hf n)

/-- The grades of a morphism form an upper set. -/
theorem isUpperSet_setOf_graded (f : Homₜ X Y) : IsUpperSet {K | Gradedₜ K f} :=
  fun _ _ h hK => graded_mono h hK

/-! ## Signature: best grade -/

local notation "bestₜ" => opNNNorm

/-! ## Axioms: best grade -/

/-- A morphism has its best grade. -/
theorem graded_best {X Y : Objₜ} (f : Homₜ X Y) : Gradedₜ (bestₜ f) f :=
  f.lipschitzWith

/-- The best grade is below every grade. -/
theorem best_le {X Y : Objₜ} {K : Gradeₜ} {f : Homₜ X Y} : Gradedₜ K f → bestₜ f ≤ K :=
  ContinuousLinearMap.opNNNorm_le_of_lipschitzWith

/-! ## Derived: best grade -/

theorem graded_iff_best_le {f : Homₜ X Y} : Gradedₜ K f ↔ bestₜ f ≤ K :=
  ⟨best_le, fun h => graded_mono h (graded_best f)⟩

/-- The best grade is the least grade. -/
theorem isLeast_best (f : Homₜ X Y) : IsLeast {K | Gradedₜ K f} (bestₜ f) :=
  ⟨graded_best f, fun _ hK => best_le hK⟩

/-- A grade below every grade is the best grade. -/
theorem best_eq_of_forall_le {f : Homₜ X Y} (h : ∀ L, Gradedₜ L f → K ≤ L) :
    Gradedₜ K f → bestₜ f = K :=
  fun hf => le_antisymm (best_le hf) (h _ (graded_best f))

/-- The best grade is submultiplicative. -/
theorem best_comp_le (g : Homₜ Y Z) (f : Homₜ X Y) : bestₜ (g ⊚ f) ≤ bestₜ g * bestₜ f :=
  best_le (graded_comp (graded_best g) (graded_best f))

theorem best_id_le (X : Objₜ) : bestₜ (𝟙ₜ X) ≤ 1 :=
  best_le graded_id

theorem best_iter_le (f : Homₜ X X) (n : ℕ) : bestₜ (iter f n) ≤ bestₜ f ^ n :=
  best_le (graded_iter (graded_best f) n)

theorem best_pow_le (f : End X) (n : ℕ) : bestₜ (f ^ n) ≤ bestₜ f ^ n :=
  best_le (graded_pow (graded_best f) n)

theorem best_list_prod_le {ι : Type*} (f : ι → End X) (l : List ι) :
    bestₜ (l.map f).prod ≤ (l.map fun i => bestₜ (f i)).prod :=
  best_le (graded_list_prod f (fun i => bestₜ (f i)) (fun i => graded_best (f i)) l)

end StructureTemplate.Examples.OpNormGraded
