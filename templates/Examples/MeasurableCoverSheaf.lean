import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Example: the sheaf template instantiated for functions and countable measurable covers

Generated from `StructureTemplates/Sheaf.lean`: the restrictions are the measurable sets of `α`, a
Boolean algebra (`MeasurableSet.Subtype.instBooleanAlgebra`), the objects are the functions `α → M`,
restricted to a measurable set by `Set.indicator`, the covers are the countable sets of measurable
sets that cover `α` (`CountableCover`, the one definition the example adds), and the laws are proved
from Mathlib's lemmas (`Set.indicator_univ`, `Set.indicator_indicator`, `Set.Countable.image2`,
`Set.Countable.biUnion`). The rest is the template's, except the `variable` line, which writes the
types out: a `variable` command elaborates a local notation that names section variables to `sorry`,
silently.

The addition at the end is the family's reason to be: a.e. strong measurability is stable and local
for these covers (`AEStronglyMeasurable.indicator`, `aestronglyMeasurable_iUnion_iff`), so, by
`hasGluing_iff_isLocal`, a.e. strongly measurable functions that are compatible on a countable
measurable cover glue to an a.e. strongly measurable function. Integrability is local only for
finite covers (`IntegrableOn.union`).
-/

namespace StructureTemplate.Examples.MeasurableCoverSheaf

variable {α M : Type*} [MeasurableSpace α] [Zero M]

/-- `S` is a countable set of measurable sets that cover `α`. -/
def CountableCover (S : Set {s : Set α // MeasurableSet s}) : Prop :=
  S.Countable ∧ ∀ a, ∃ s ∈ S, a ∈ (s : Set α)

/-! ## Signature -/

local notation "Tₜ" => {s : Set α // MeasurableSet s}
local notation "Xₜ" => α → M
local notation "stopₜ" => fun (s : {s : Set α // MeasurableSet s}) (f : α → M) => Set.indicator s f
local notation "Coverₜ" => CountableCover

/-! ## Axioms: action -/

@[simp] theorem stop_top (x : Xₜ) : stopₜ ⊤ x = x :=
  Set.indicator_univ x

@[simp] theorem stop_stop (σ τ : Tₜ) (x : Xₜ) : stopₜ σ (stopₜ τ x) = stopₜ (σ ⊓ τ) x :=
  Set.indicator_indicator (σ : Set α) τ x

variable {σ τ : {s : Set α // MeasurableSet s}} {S : Set {s : Set α // MeasurableSet s}}
  {x y : α → M} {p q : (α → M) → Prop} {f g : (α → M) → α → M}

/-! ## Derived: action -/

theorem stop_comm (σ τ : Tₜ) (x : Xₜ) : stopₜ σ (stopₜ τ x) = stopₜ τ (stopₜ σ x) := by
  rw [stop_stop (σ := σ) (τ := τ) (x := x), stop_stop (σ := τ) (τ := σ) (x := x), inf_comm]

theorem stop_stop_of_le (h : σ ≤ τ) (x : Xₜ) : stopₜ σ (stopₜ τ x) = stopₜ σ x := by
  rw [stop_stop (σ := σ) (τ := τ) (x := x), inf_eq_left.2 h]

theorem stop_idem (τ : Tₜ) (x : Xₜ) : stopₜ τ (stopₜ τ x) = stopₜ τ x :=
  stop_stop_of_le le_rfl x

/-- A property is stable if the restrictions preserve it. -/
def IsStable (p : Xₜ → Prop) : Prop :=
  ∀ x, p x → ∀ τ, p (stopₜ τ x)

/-- A map is natural if it commutes with the restrictions. -/
def IsNatural (f : Xₜ → Xₜ) : Prop :=
  ∀ τ x, f (stopₜ τ x) = stopₜ τ (f x)

theorem isNatural_id : IsNatural (id : Xₜ → Xₜ) :=
  fun _ _ => rfl

theorem isNatural_stop (σ : Tₜ) : IsNatural (stopₜ σ : Xₜ → Xₜ) :=
  fun τ x => stop_comm σ τ x

theorem IsNatural.comp (hf : IsNatural f) (hg : IsNatural g) : IsNatural (f ∘ g) :=
  fun τ x => (congrArg f (hg τ x)).trans (hf τ (g x))

/-- Where two natural maps agree is stable. -/
theorem isStable_setOf_eq (hf : IsNatural f) (hg : IsNatural g) : IsStable fun x => f x = g x :=
  fun x (h : f x = g x) τ => show f (stopₜ τ x) = g (stopₜ τ x) by rw [hf τ x, hg τ x, h]

/-- The stable interior of `p`: the objects whose restrictions all satisfy `p`. -/
def stableInterior (p : Xₜ → Prop) (x : Xₜ) : Prop :=
  ∀ τ, p (stopₜ τ x)

theorem isStable_stableInterior (p : Xₜ → Prop) : IsStable (stableInterior p) :=
  fun x hx σ τ => by rw [stop_stop (σ := τ) (τ := σ) (x := x)]; exact hx _

theorem stableInterior_le (hx : stableInterior p x) : p x := by
  have h := hx ⊤
  rwa [stop_top (x := x)] at h

/-- The stable interior is the largest stable property below `p`. -/
theorem IsStable.le_stableInterior (hq : IsStable q) (h : ∀ x, q x → p x) (hx : q x) :
    stableInterior p x :=
  fun τ => h _ (hq x hx τ)

/-- `p` holds locally at `x`: it holds for the restrictions of `x` to the pieces of a cover. -/
def Locally (p : Xₜ → Prop) (x : Xₜ) : Prop :=
  ∃ S, Coverₜ S ∧ ∀ τ ∈ S, p (stopₜ τ x)

/-- `p` is local: it holds wherever it holds locally. -/
def IsLocal (p : Xₜ → Prop) : Prop :=
  ∀ x, Locally p x → p x

theorem Locally.mono (h : ∀ x, p x → q x) (hx : Locally p x) : Locally q x :=
  let ⟨S, hS, hx⟩ := hx
  ⟨S, hS, fun τ hτ => h _ (hx τ hτ)⟩

/-- A local property holds where a property that implies it holds locally. -/
theorem IsLocal.of_locally (hq : IsLocal q) (h : ∀ x, p x → q x) (hx : Locally p x) : q x :=
  hq x (hx.mono h)

theorem IsLocal.and (hp : IsLocal p) (hq : IsLocal q) : IsLocal fun x => p x ∧ q x :=
  fun x hx => ⟨hp x (hx.mono fun _ h => h.1), hq x (hx.mono fun _ h => h.2)⟩

theorem isLocal_forall {ι : Sort*} {p : ι → Xₜ → Prop} (hp : ∀ i, IsLocal (p i)) :
    IsLocal fun x => ∀ i, p i x :=
  fun x hx i => hp i x (hx.mono fun _ h => h i)

/-- What holds locally is stable when the property is. -/
theorem IsStable.locally (hp : IsStable p) : IsStable (Locally p) :=
  fun x ⟨S, hS, hx⟩ σ => ⟨S, hS, fun τ hτ => by
    rw [stop_comm τ σ x]
    exact hp _ (hx τ hτ) σ⟩

/-- Along a natural map, "locally" pulls back. -/
theorem IsNatural.locally_comp (hf : IsNatural f) :
    Locally (fun x => p (f x)) x ↔ Locally p (f x) :=
  exists_congr fun _ => and_congr_right fun _ => forall₂_congr fun τ _ => by rw [← hf τ x]

theorem IsLocal.comp (hp : IsLocal p) (hf : IsNatural f) : IsLocal fun x => p (f x) :=
  fun x hx => hp (f x) (hf.locally_comp.1 hx)

/-- The stable interior of a local property is local. -/
theorem IsLocal.stableInterior (hp : IsLocal p) : IsLocal (stableInterior p) :=
  fun x ⟨S, hS, hx⟩ τ => hp _ ⟨S, hS, fun σ hσ => by rw [stop_comm σ τ x]; exact hx σ hσ τ⟩

/-! ## Axioms: covers -/

/-- The top alone covers. -/
theorem cover_top : Coverₜ ({⊤} : Set Tₜ) :=
  ⟨Set.countable_singleton _, fun _ => ⟨⊤, rfl, Set.mem_univ _⟩⟩

/-- The meets of the pieces of two covers cover. -/
theorem cover_inf {S S' : Set Tₜ} (hS : Coverₜ S) (hS' : Coverₜ S') :
    Coverₜ (Set.image2 (· ⊓ ·) S S') := by
  refine ⟨hS.1.image2 hS'.1 _, fun a => ?_⟩
  obtain ⟨s, hs, has⟩ := hS.2 a
  obtain ⟨s', hs', has'⟩ := hS'.2 a
  exact ⟨s ⊓ s', Set.mem_image2_of_mem hs hs', Set.mem_inter has has'⟩

/-! ## Derived: covers -/

/-- What holds holds locally. -/
theorem Locally.of_prop (hx : p x) : Locally p x :=
  ⟨{⊤}, cover_top, fun τ hτ => by rw [Set.mem_singleton_iff.1 hτ, stop_top (x := x)]; exact hx⟩

theorem IsLocal.locally_iff (hp : IsLocal p) : Locally p x ↔ p x :=
  ⟨hp x, Locally.of_prop⟩

theorem isLocal_true : IsLocal fun _ : Xₜ => True :=
  fun _ _ => trivial

/-- Two stable properties hold locally together if and only if each does. -/
theorem IsStable.locally_and (hp : IsStable p) (hq : IsStable q) :
    Locally (fun x => p x ∧ q x) x ↔ Locally p x ∧ Locally q x := by
  refine ⟨fun h => ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2⟩, ?_⟩
  rintro ⟨⟨S, hS, hp'⟩, ⟨S', hS', hq'⟩⟩
  refine ⟨_, cover_inf (hS := hS) (hS' := hS'), ?_⟩
  rintro _ ⟨σ, hσ, σ', hσ', rfl⟩
  have h₁ := hp _ (hp' σ hσ) σ'
  have h₂ := hq _ (hq' σ' hσ') σ
  rw [stop_stop (σ := σ') (τ := σ) (x := x), inf_comm] at h₁
  rw [stop_stop (σ := σ) (τ := σ') (x := x)] at h₂
  exact ⟨h₁, h₂⟩

/-! ## Axioms: separation -/

/-- Objects with the same restrictions to the pieces of a cover are equal. -/
theorem eq_of_stop_eq {S : Set Tₜ} (hS : Coverₜ S) {x y : Xₜ}
    (h : ∀ τ ∈ S, stopₜ τ x = stopₜ τ y) : x = y := by
  funext a
  obtain ⟨s, hs, ha⟩ := hS.2 a
  have h' := congrFun (h s hs) a
  beta_reduce at h'
  rwa [Set.indicator_of_mem ha, Set.indicator_of_mem ha] at h'

/-! ## Derived: separation -/

theorem eq_iff_stop_eq (hS : Coverₜ S) : x = y ↔ ∀ τ ∈ S, stopₜ τ x = stopₜ τ y :=
  ⟨fun h _ _ => h ▸ rfl, eq_of_stop_eq hS⟩

/-- Where two natural maps agree is local. -/
theorem isLocal_setOf_eq (hf : IsNatural f) (hg : IsNatural g) : IsLocal fun x => f x = g x :=
  fun x ⟨S, hS, hx⟩ => eq_of_stop_eq hS fun τ hτ => by rw [← hf τ x, ← hg τ x]; exact hx τ hτ

/-- Two natural maps that agree on `p` agree where `p` holds locally. -/
theorem eq_of_locally (hf : IsNatural f) (hg : IsNatural g) (h : ∀ x, p x → f x = g x)
    (hx : Locally p x) : f x = g x :=
  (isLocal_setOf_eq hf hg).of_locally h hx

/-! ## Axioms: gluing -/

/-- A family that is compatible on a cover glues: if `x σ` and `x τ` agree on `σ ⊓ τ` for all
pieces `σ`, `τ`, some object agrees with each `x τ` on `τ`. -/
theorem exists_gluing {S : Set Tₜ} (hS : Coverₜ S) (x : Tₜ → Xₜ)
    (hx : ∀ σ ∈ S, ∀ τ ∈ S, stopₜ (σ ⊓ τ) (x σ) = stopₜ (σ ⊓ τ) (x τ)) :
    ∃ y, ∀ τ ∈ S, stopₜ τ y = stopₜ τ (x τ) := by
  choose s hs has using hS.2
  refine ⟨fun a => x (s a) a, fun τ hτ => funext fun a => ?_⟩
  beta_reduce
  by_cases ha : a ∈ (τ : Set α)
  · have h' := congrFun (hx (s a) (hs a) τ hτ) a
    beta_reduce at h'
    have hm : a ∈ ((s a ⊓ τ : Tₜ) : Set α) := Set.mem_inter (has a) ha
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm] at h'
    rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
    exact h'
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]

/-! ## Derived: gluing -/

/-- A family is compatible on `S` if its members agree on the meets of the pieces. -/
def IsCompatible (S : Set Tₜ) (x : Tₜ → Xₜ) : Prop :=
  ∀ σ ∈ S, ∀ τ ∈ S, stopₜ (σ ⊓ τ) (x σ) = stopₜ (σ ⊓ τ) (x τ)

/-- `y` glues the family `x` on `S`: it agrees with each `x τ` on `τ`. -/
def IsGluing (S : Set Tₜ) (x : Tₜ → Xₜ) (y : Xₜ) : Prop :=
  ∀ τ ∈ S, stopₜ τ y = stopₜ τ (x τ)

/-- The restrictions of one object are compatible, and glue to it. -/
theorem isCompatible_const (S : Set Tₜ) (y : Xₜ) : IsCompatible S fun _ => y :=
  fun _ _ _ _ => rfl

theorem isGluing_const (S : Set Tₜ) (y : Xₜ) : IsGluing S (fun _ => y) y :=
  fun _ _ => rfl

/-- A gluing is unique. -/
theorem IsGluing.unique (hS : Coverₜ S) {x : Tₜ → Xₜ} {y y' : Xₜ} (hy : IsGluing S x y)
    (hy' : IsGluing S x y') : y = y' :=
  eq_of_stop_eq hS fun τ hτ => (hy τ hτ).trans (hy' τ hτ).symm

theorem existsUnique_gluing (hS : Coverₜ S) {x : Tₜ → Xₜ} (hx : IsCompatible S x) :
    ∃! y, IsGluing S x y :=
  let ⟨y, hy⟩ := exists_gluing (hS := hS) (x := x) (hx := hx)
  ⟨y, hy, fun _ hy' => hy'.unique hS hy⟩

/-- The gluing of a compatible family. (`noncomputable`: it is chosen.) -/
noncomputable def glue (hS : Coverₜ S) (x : Tₜ → Xₜ) (hx : IsCompatible S x) : Xₜ :=
  (exists_gluing (hS := hS) (x := x) (hx := hx)).choose

theorem isGluing_glue (hS : Coverₜ S) (x : Tₜ → Xₜ) (hx : IsCompatible S x) :
    IsGluing S x (glue hS x hx) :=
  (exists_gluing (hS := hS) (x := x) (hx := hx)).choose_spec

theorem eq_glue_iff (hS : Coverₜ S) {x : Tₜ → Xₜ} (hx : IsCompatible S x) :
    y = glue hS x hx ↔ IsGluing S x y :=
  ⟨fun h => h ▸ isGluing_glue hS x hx, fun h => h.unique hS (isGluing_glue hS x hx)⟩

@[simp] theorem glue_const (hS : Coverₜ S) (y : Xₜ) :
    glue hS (fun _ => y) (isCompatible_const S y) = y :=
  ((eq_glue_iff hS (isCompatible_const S y)).2 (isGluing_const S y)).symm

/-- `p` has gluings: compatible families in `p` glue in `p`. -/
def HasGluing (p : Xₜ → Prop) : Prop :=
  ∀ S, Coverₜ S → ∀ x, IsCompatible S x → (∀ τ ∈ S, p (stopₜ τ (x τ))) → ∃ y, p y ∧ IsGluing S x y

/-- A property has gluings if and only if it is local: the objects with a property form a sheaf if
and only if the property is local. -/
theorem hasGluing_iff_isLocal : HasGluing p ↔ IsLocal p := by
  refine ⟨fun h x ⟨S, hS, hx⟩ => ?_, fun h S hS x hx hp => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := h S hS (fun _ => x) (isCompatible_const S x) hx
    rwa [hyx.unique hS (isGluing_const S x)] at hy
  · obtain ⟨y, hy⟩ := exists_gluing (hS := hS) (x := x) (hx := hx)
    exact ⟨y, h y ⟨S, hS, fun τ hτ => (hy τ hτ).symm ▸ hp τ hτ⟩, hy⟩

/-! ## Axioms: transitivity -/

/-- Covers of the pieces of a cover make a cover, up to refinement: if `S` covers and each `σ ∈ S`
has a cover `R σ`, a cover refines the meets `σ ⊓ τ` with `σ ∈ S` and `τ ∈ R σ`. -/
theorem cover_trans {S : Set Tₜ} {R : Tₜ → Set Tₜ} (hS : Coverₜ S) (hR : ∀ σ ∈ S, Coverₜ (R σ)) :
    ∃ S', Coverₜ S' ∧ ∀ ρ ∈ S', ∃ σ ∈ S, ∃ τ ∈ R σ, ρ ≤ σ ⊓ τ := by
  have mem {ρ : Tₜ} (hρ : ρ ∈ ⋃ σ ∈ S, (σ ⊓ ·) '' R σ) : ∃ σ ∈ S, ∃ τ ∈ R σ, σ ⊓ τ = ρ := by
    simpa only [Set.mem_iUnion, Set.mem_image, exists_prop] using hρ
  refine ⟨⋃ σ ∈ S, (σ ⊓ ·) '' R σ, ⟨hS.1.biUnion fun σ hσ => (hR σ hσ).1.image _, fun a => ?_⟩,
    fun ρ hρ => ?_⟩
  · obtain ⟨σ, hσ, haσ⟩ := hS.2 a
    obtain ⟨τ, hτ, haτ⟩ := (hR σ hσ).2 a
    exact ⟨σ ⊓ τ, Set.mem_biUnion hσ ⟨τ, hτ, rfl⟩, Set.mem_inter haσ haτ⟩
  · obtain ⟨σ, hσ, τ, hτ, rfl⟩ := mem hρ
    exact ⟨σ, hσ, τ, hτ, le_rfl⟩

/-! ## Derived: transitivity -/

/-- A stable property that holds locally locally holds locally. -/
theorem IsStable.locally_locally (hp : IsStable p) : Locally (Locally p) x ↔ Locally p x := by
  refine ⟨fun ⟨S, hS, h⟩ => ?_, Locally.of_prop⟩
  choose! R hR hRp using h
  obtain ⟨S', hS', hle⟩ := cover_trans (hS := hS) (hR := hR)
  refine ⟨S', hS', fun ρ hρ => ?_⟩
  obtain ⟨σ, hσ, τ, hτ, hρ⟩ := hle ρ hρ
  have h := hp _ (hRp σ hσ τ hτ) ρ
  rwa [stop_stop (σ := τ) (τ := σ) (x := x), stop_stop (σ := ρ) (τ := τ ⊓ σ) (x := x),
    inf_eq_left.2 (hρ.trans_eq (inf_comm σ τ))] at h

/-- Induction: if `p` implies that a stable `q` holds locally, so does `p` locally. -/
theorem IsStable.locally_induction (hq : IsStable q) (h : ∀ x, p x → Locally q x)
    (hx : Locally p x) : Locally q x :=
  hq.locally_locally.1 (hx.mono h)

/-- What holds locally is local, for a stable property. -/
theorem IsStable.isLocal_locally (hp : IsStable p) : IsLocal (Locally p) :=
  fun _ hx => hp.locally_locally.1 hx

/-- The bind lemma: `p` implies that a stable `q` holds locally if and only if `p` locally does. -/
theorem IsStable.forall_locally_iff (hq : IsStable q) :
    (∀ x, p x → Locally q x) ↔ ∀ x, Locally p x → Locally q x :=
  ⟨fun h _ hx => hq.locally_induction h hx, fun h x hx => h x (Locally.of_prop hx)⟩

/-! ## Addition: a.e. strong measurability is stable and local -/

section AEStronglyMeasurable

variable [TopologicalSpace M] (μ : MeasureTheory.Measure α)

theorem isStable_aestronglyMeasurable :
    IsStable fun f : α → M => MeasureTheory.AEStronglyMeasurable f μ :=
  fun _ hf τ => hf.indicator τ.property

variable [TopologicalSpace.PseudoMetrizableSpace M]

/-- A function is a.e. strongly measurable when its restrictions to the pieces of a countable
measurable cover are. -/
theorem isLocal_aestronglyMeasurable :
    IsLocal fun f : α → M => MeasureTheory.AEStronglyMeasurable f μ := by
  rintro f ⟨S, ⟨hc, hu⟩, h⟩
  have := hc.to_subtype
  have hU : (⋃ s : S, ((s : {s : Set α // MeasurableSet s}) : Set α)) = Set.univ :=
    Set.eq_univ_of_forall fun a =>
      let ⟨s, hs, ha⟩ := hu a
      Set.mem_iUnion.2 ⟨⟨s, hs⟩, ha⟩
  rw [← MeasureTheory.Measure.restrict_univ (μ := μ), ← hU, aestronglyMeasurable_iUnion_iff]
  exact fun s => (aestronglyMeasurable_indicator_iff s.val.property).1 (h s s.property)

/-- A.e. strongly measurable functions compatible on a countable measurable cover glue to an a.e.
strongly measurable function. -/
theorem hasGluing_aestronglyMeasurable :
    HasGluing fun f : α → M => MeasureTheory.AEStronglyMeasurable f μ :=
  hasGluing_iff_isLocal.2 (isLocal_aestronglyMeasurable μ)

end AEStronglyMeasurable

end StructureTemplate.Examples.MeasurableCoverSheaf
