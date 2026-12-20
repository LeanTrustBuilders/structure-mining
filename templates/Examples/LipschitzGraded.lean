import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Example: the graded template instantiated for `LipschitzWith`

Generated from `StructureTemplates/Graded.lean`: the objects are pseudo-emetric spaces (bundled, so
that every object carries its instance), the morphisms are functions, the grades are `ℝ≥0`, and
`Gradedₜ K f` is `LipschitzWith K f`. The axioms are Mathlib's lemmas (`LipschitzWith.comp`,
`LipschitzWith.id`, `LipschitzWith.weaken`), the signature axioms of the monoid and the order of the
grades are dropped (`ℝ≥0` has them), and so is the best-grade block: Mathlib has no least Lipschitz
constant of a function (the operator norm of a continuous linear map is one, see the template's
docstring). Every other line is the template's, unchanged, plus a bridge to Mathlib's iterates at
the end.
-/

namespace StructureTemplate.Examples.LipschitzGraded

open CategoryTheory NNReal

/-- The objects: pseudo-emetric spaces, bundled. -/
abbrev Obj : Type 1 := Bundled PseudoEMetricSpace

instance (X : Obj) : PseudoEMetricSpace X := X.str

/-! ## Signature -/

local notation "Objₜ" => Obj
local notation "Homₜ " X:max Y:max => (X → Y)
local infixr:80 " ⊚ " => Function.comp
local notation:max "𝟙ₜ " X:max => (@id X)
local notation "Gradeₜ" => ℝ≥0
local notation "Gradedₜ" => LipschitzWith

/-! ## Axioms: category -/

/-- Composition is associative. -/
theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  Function.comp_assoc h g f

/-- The identity is a unit on the left. -/
@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  Function.id_comp f

/-- The identity is a unit on the right. -/
@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  Function.comp_id f

/-! ## Axioms: grading -/

/-- Grades multiply along composition. -/
theorem graded_comp {X Y Z : Objₜ} {K₁ K₂ : Gradeₜ} {g : Homₜ Y Z} {f : Homₜ X Y} :
    Gradedₜ K₁ g → Gradedₜ K₂ f → Gradedₜ (K₁ * K₂) (g ⊚ f) :=
  fun hg hf => hg.comp hf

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
  fun h hf => hf.weaken h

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

/-! ## Additions: Mathlib's iterates -/

theorem iter_eq_iterate (f : Homₜ X X) : ∀ n : ℕ, iter f n = f^[n]
  | 0 => rfl
  | n + 1 => by rw [iter_succ, iter_eq_iterate f n, Function.iterate_succ]

/-- `LipschitzWith.iterate`, from the template. -/
example {f : Homₜ X X} (hf : Gradedₜ K f) (n : ℕ) : Gradedₜ (K ^ n) f^[n] :=
  iter_eq_iterate f n ▸ graded_iter hf n

end StructureTemplate.Examples.LipschitzGraded
