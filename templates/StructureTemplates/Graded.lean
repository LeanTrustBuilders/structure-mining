import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Order.Bounds.Defs

/-!
# API template: morphisms graded by a monoid

A predicate `Gradedₜ K f` on the morphisms of a category, indexed by the elements `K` of a monoid
(`f` is `K`-Lipschitz), such that grades multiply along composition and the identity has grade
`1`: the grades of what composition builds (iterates, powers and products of endomorphisms), the
submonoids the grading singles out, and the category of the morphisms of grade `1`. Two optional
blocks: order (the grades are ordered and a grade can be raised, like a Lipschitz constant) and
best grade (each morphism has a least grade, like the operator norm, which is then
submultiplicative).

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For Lipschitz maps between
   pseudo-emetric spaces: `local notation "Homₜ " X:max Y:max => (X → Y)`,
   `local infixr:80 " ⊚ " => Function.comp`, `local notation:max "𝟙ₜ " X:max => (@id X)`,
   `local notation "Gradeₜ" => NNReal`, `local notation "Gradedₜ" => LipschitzWith`.
   Declare the variables before the notations that name them: a local notation can name a section
   variable declared above it, not one declared below it.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations (`graded_comp` is `fun hg hf => hg.comp hf` for
   `LipschitzWith`). The derived proofs pass arguments to the axioms by name
   (`comp_assoc (h := h) (g := g) (f := f)`), so an extra explicit argument of the family's
   theorems does not break them. Drop the blocks that do not apply.
4. **Rename** to the family's conventions (`LipschitzWith.comp`, `LipschitzWith.weaken`,
   `LipschitzWith.iterate`). The derived proofs use only the axioms, so they compile with few
   changes.
5. **Check** with `#lint`.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects, morphisms and grades live in `Type` here; use the family's universes.
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object,
  such as `[PseudoEMetricSpace X]`, a context of variables) or to single statements.
* **Objects.** An object need not be a type, and objects that carry instances can be bundled
  (`CategoryTheory.Bundled PseudoEMetricSpace`) or declared once as variables with their instances.
  Only `gradeOneCategory` needs a type of objects.
* **The monoid of grades.** It need not be commutative, and its law need not be the obvious one:
  Hölder maps (`HolderWith C r`) are graded by pairs `(C, r)` with the law
  `(Cg, rg) * (Cf, rf) = (Cg * Cf ^ rg, rg * rf)` of `HolderWith.comp`, a semidirect product, not
  the product monoid. A family may write the grade of `g ⊚ f` in the other order
  (`AntilipschitzWith.comp` gives `Kf * Kg` for `g ∘ f`): over a commutative monoid, rewrite with
  `mul_comm` in the proof of `graded_comp`. A predicate closed under composition (`Continuous`,
  `Measurable`, `LocallyLipschitz`) is the grading by the trivial monoid, and an exact grade
  (`Gradedₜ K f` is `deg f = K`: the degree of isogenies, `natDegree` under `Polynomial.comp`) is a
  functor to the monoid; the order block does not apply to an exact grade.
* **What the family already has.** Functions have `f^[n]` and the monoid `Function.End`, linear
  maps `Module.End`: state the derived results for them (prove `iter f n = f^[n]` once) and drop
  `iter` and `End`. When the morphisms already form a Mathlib category, state the grade-one
  category as a `MorphismProperty` that is `IsMultiplicative`.
* **Endomorphisms.** `End X` is a type synonym: unification sees through it, instance search does
  not. A notation that needs an instance on the morphisms (`LipschitzWith K ⇑f`, `‖f‖₊`) fails on
  an endomorphism; point it at a definition that takes the family's morphisms
  (`Examples/OpNormGraded.lean`), or use the family's own monoid of endomorphisms.
* **Names.** Follow the family and Mathlib: `LipschitzWith.comp`, `LipschitzWith.id`,
  `LipschitzWith.weaken` (whose argument order differs from `graded_mono`), `LipschitzWith.iterate`,
  `LipschitzWith.pow_end`, `LipschitzWith.list_prod`; for a best grade, `opNorm_comp_le`.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form, and rewrite proofs that do not fit.
* **Additions.** Add what the family needs beyond the template (the grade of a pairing `liftₜ f g`
  is `max K₁ K₂` for `LipschitzWith.prodMk`, which needs products: template `Products`); if it is
  general, it may belong in the template too.

## Mathlib cases

`LipschitzWith K` on functions between pseudo-emetric spaces (grading, order;
`Examples/LipschitzGraded.lean`), and on continuous linear maps with the best grade `‖f‖₊`
(`ContinuousLinearMap.lipschitzWith`, `ContinuousLinearMap.opNNNorm_le_of_lipschitzWith`; every
block, `Examples/OpNormGraded.lean`); `AntilipschitzWith K`; `HolderWith C r` with the semidirect
law above. No Mathlib class bundles a grading.
-/

namespace StructureTemplate.Graded

/-! ## Signature -/

/-- The objects. -/
axiom TObj : Type
/-- The morphisms from `X` to `Y`. -/
axiom THom : TObj → TObj → Type
/-- Composition: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `X`. -/
axiom tid (X : TObj) : THom X X
/-- The grades. -/
axiom TGrade : Type
/-- The grades form a monoid. -/
axiom instMonoid : Monoid TGrade

noncomputable instance : Monoid TGrade := instMonoid

/-- `f` has grade `K` (`f` is `K`-Lipschitz). -/
axiom tgraded {X Y : TObj} : TGrade → THom X Y → Prop

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local notation "Gradeₜ" => TGrade
local notation "Gradedₜ" => tgraded

/-! ## Axioms: category -/

/-- Composition is associative. -/
axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

/-- The identity is a unit on the left. -/
@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

/-- The identity is a unit on the right. -/
@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Axioms: grading -/

/-- Grades multiply along composition. -/
axiom graded_comp {X Y Z : Objₜ} {K₁ K₂ : Gradeₜ} {g : Homₜ Y Z} {f : Homₜ X Y} :
    Gradedₜ K₁ g → Gradedₜ K₂ f → Gradedₜ (K₁ * K₂) (g ⊚ f)

/-- The identity has grade `1`. -/
axiom graded_id {X : Objₜ} : Gradedₜ 1 (𝟙ₜ X)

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

/-! ## Signature: order -/

/-- The grades are partially ordered. -/
axiom instPartialOrder : PartialOrder TGrade

noncomputable instance : PartialOrder TGrade := instPartialOrder

/-! ## Axioms: order -/

/-- A grade can be raised. -/
axiom graded_mono {X Y : Objₜ} {K K' : Gradeₜ} {f : Homₜ X Y} : K ≤ K' → Gradedₜ K f → Gradedₜ K' f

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

/-- The best grade of a morphism (its Lipschitz constant, its operator norm). -/
axiom tbest {X Y : Objₜ} : Homₜ X Y → Gradeₜ

local notation "bestₜ" => tbest

/-! ## Axioms: best grade -/

/-- A morphism has its best grade. -/
axiom graded_best {X Y : Objₜ} (f : Homₜ X Y) : Gradedₜ (bestₜ f) f

/-- The best grade is below every grade. -/
axiom best_le {X Y : Objₜ} {K : Gradeₜ} {f : Homₜ X Y} : Gradedₜ K f → bestₜ f ≤ K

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

end StructureTemplate.Graded
