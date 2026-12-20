import Mathlib.Algebra.Notation.Indicator
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.SmallSets

/-!
# Example: the germ template instantiated for indicators along small sets

Generated from `StructureTemplates/Germ.lean`: the objects are the functions `α → M`, restricted to
a set by `Set.indicator`, the filter is `l.smallSets` for a filter `l` on `α`, and the axioms are
Mathlib's lemmas (`Set.indicator_univ`, `Set.indicator_indicator`, `Filter.tendsto_smallSets_iff`,
`Filter.eventually_smallSets`). The rest is the template's, with two changes:

* an object does not determine the filter `l`, so the definitions take it explicitly, as
  `Filter.Germ l M` and `=ᶠ[l]` do: `Locally l p x`, `IsLocal l p`, `LocallyEq l x y`, `mk l x`, and
  `germSetoid l M`, `QGerm l M`;
* the `variable` line writes the types out: a `variable` command elaborates a local notation that
  names section variables to `sorry`, silently.

The addition at the end checks the template against Mathlib: local equality is `=ᶠ[l]`
(`locallyEq_iff_eventuallyEq`), so the germs are Mathlib's `Filter.Germ l M` (`qgermEquiv`).
-/

namespace StructureTemplate.Examples.IndicatorGerm

variable {α : Type*} {l : Filter α} {M : Type*} [Zero M]

/-! ## Signature -/

local notation "Tₜ" => Set α
local notation "Xₜ" => α → M
local notation "stopₜ" => Set.indicator
local notation "Fₜ" => l.smallSets

/-! ## Axioms: action -/

@[simp] theorem stop_top (x : Xₜ) : stopₜ ⊤ x = x :=
  Set.indicator_univ x

@[simp] theorem stop_stop (σ τ : Tₜ) (x : Xₜ) : stopₜ σ (stopₜ τ x) = stopₜ (σ ⊓ τ) x :=
  Set.indicator_indicator σ τ x

variable {σ τ : Set α} {x y z : α → M} {p q : (α → M) → Prop} {f g : (α → M) → α → M}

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

variable (l) in
/-- `p` holds locally at `x`: `p (stopₜ τ x)` for small `τ`. -/
def Locally (p : Xₜ → Prop) (x : Xₜ) : Prop :=
  ∀ᶠ τ in Fₜ, p (stopₜ τ x)

variable (l) in
/-- `p` is local: it holds wherever it holds locally. -/
def IsLocal (p : Xₜ → Prop) : Prop :=
  ∀ x, Locally l p x → p x

theorem Locally.mono (h : ∀ x, p x → q x) (hx : Locally l p x) : Locally l q x :=
  Filter.Eventually.mono hx fun _ => h _

/-- A stable property that holds holds locally. -/
theorem Locally.of_prop (hp : IsStable p) (hx : p x) : Locally l p x :=
  Filter.Eventually.of_forall fun τ => hp x hx τ

theorem locally_and : Locally l (fun x => p x ∧ q x) x ↔ Locally l p x ∧ Locally l q x :=
  Filter.eventually_and

theorem Locally.and (hp : Locally l p x) (hq : Locally l q x) : Locally l (fun x => p x ∧ q x) x :=
  locally_and.2 ⟨hp, hq⟩

theorem IsLocal.and (hp : IsLocal l p) (hq : IsLocal l q) : IsLocal l fun x => p x ∧ q x :=
  fun x hx => ⟨hp x (hx.mono fun _ h => h.1), hq x (hx.mono fun _ h => h.2)⟩

theorem IsLocal.locally_iff (hl : IsLocal l p) (hs : IsStable p) : Locally l p x ↔ p x :=
  ⟨hl x, Locally.of_prop hs⟩

variable (l) in
/-- `x` and `y` are locally equal: their restrictions to small `τ` agree. This is
`(stopₜ · x) =ᶠ[Fₜ] (stopₜ · y)`. -/
def LocallyEq (x y : Xₜ) : Prop :=
  ∀ᶠ τ in Fₜ, stopₜ τ x = stopₜ τ y

@[refl] theorem LocallyEq.refl (x : Xₜ) : LocallyEq l x x :=
  Filter.Eventually.of_forall fun _ => rfl

theorem LocallyEq.of_eq (h : x = y) : LocallyEq l x y :=
  h ▸ LocallyEq.refl x

@[symm] theorem LocallyEq.symm (h : LocallyEq l x y) : LocallyEq l y x :=
  Filter.Eventually.mono h fun _ => Eq.symm

@[trans] theorem LocallyEq.trans (h : LocallyEq l x y) (h' : LocallyEq l y z) : LocallyEq l x z :=
  Filter.Eventually.mono (Filter.Eventually.and h h') fun _ e => e.1.trans e.2

/-- What holds locally respects local equality. -/
theorem LocallyEq.locally_iff (h : LocallyEq l x y) : Locally l p x ↔ Locally l p y :=
  Filter.eventually_congr (Filter.Eventually.mono h fun _ e => by rw [e])

/-- A stable local property respects local equality. -/
theorem IsLocal.congr (hl : IsLocal l p) (hs : IsStable p) (h : LocallyEq l x y) (hx : p x) : p y :=
  hl y (h.locally_iff.1 (Locally.of_prop hs hx))

theorem IsNatural.locallyEq (hf : IsNatural f) (h : LocallyEq l x y) : LocallyEq l (f x) (f y) :=
  Filter.Eventually.mono h fun τ e => by rw [← hf τ x, ← hf τ y, e]

variable (l M) in
/-- Local equality, as a setoid. -/
@[instance_reducible] def germSetoid : Setoid (α → M) :=
  ⟨LocallyEq l, ⟨LocallyEq.refl, LocallyEq.symm, LocallyEq.trans⟩⟩

variable (l M) in
/-- The germs: the objects up to local equality. -/
abbrev QGerm : Type _ :=
  Quotient (germSetoid l M)

variable (l) in
/-- The germ of an object. -/
def mk (x : Xₜ) : QGerm l M :=
  Quotient.mk _ x

theorem mk_eq_mk : mk l x = mk l y ↔ LocallyEq l x y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem mk_surjective : Function.Surjective (mk l : Xₜ → QGerm l M) :=
  Quotient.mk_surjective

/-- A natural map, on the germs. -/
def qmap (hf : IsNatural f) : QGerm l M → QGerm l M :=
  Quotient.map f fun _ _ h => hf.locallyEq h

@[simp] theorem qmap_mk (hf : IsNatural f) (x : Xₜ) : qmap hf (mk l x) = mk l (f x) :=
  rfl

/-- What holds locally, as a property of the germs. -/
def GermLocally (p : Xₜ → Prop) : QGerm l M → Prop :=
  Quotient.lift (Locally l p) fun _ _ h => propext h.locally_iff

@[simp] theorem germLocally_mk (p : Xₜ → Prop) (x : Xₜ) : GermLocally p (mk l x) ↔ Locally l p x :=
  Iff.rfl

/-- A germ as a germ of Mathlib: the germ of `x` is the germ along `Fₜ` of `τ ↦ stopₜ τ x`. -/
noncomputable def toGerm : QGerm l M → Filter.Germ Fₜ Xₜ :=
  Quotient.lift (fun x => ((fun τ => stopₜ τ x : Tₜ → Xₜ) : Filter.Germ Fₜ Xₜ))
    fun _ _ h => Filter.Germ.coe_eq.2 h

@[simp] theorem toGerm_mk (x : Xₜ) :
    toGerm (mk l x) = ((fun τ => stopₜ τ x : Tₜ → Xₜ) : Filter.Germ Fₜ Xₜ) :=
  rfl

theorem toGerm_injective : Function.Injective (toGerm : QGerm l M → Filter.Germ Fₜ Xₜ) := by
  intro g g' h
  obtain ⟨x, rfl⟩ := mk_surjective g
  obtain ⟨y, rfl⟩ := mk_surjective g'
  rw [toGerm_mk, toGerm_mk] at h
  exact mk_eq_mk.2 (Filter.Germ.coe_eq.1 h)

/-! ## Axioms: pullback -/

/-- `τ ⊓ ρ` is small when `τ` is: the pullback of a cover is a cover. -/
theorem tendsto_inf_right (ρ : Tₜ) : Filter.Tendsto (· ⊓ ρ) Fₜ Fₜ :=
  Filter.tendsto_smallSets_iff.2 fun _ ht =>
    Filter.Eventually.mono (Filter.eventually_smallSets_subset.2 ht) fun _ hs =>
      Set.inter_subset_left.trans hs

/-! ## Derived: pullback -/

theorem tendsto_inf_left (ρ : Tₜ) : Filter.Tendsto (ρ ⊓ ·) Fₜ Fₜ := by
  simpa only [inf_comm] using tendsto_inf_right (ρ := ρ)

/-- What holds for small restrictions holds for `τ ⊓ σ` for small `τ`, for every `σ`. -/
theorem eventually_inf_of_eventually {r : Tₜ → Prop} (h : ∀ᶠ τ in Fₜ, r τ) :
    ∀ᶠ σ in Fₜ, ∀ᶠ τ in Fₜ, r (τ ⊓ σ) :=
  Filter.Eventually.of_forall fun σ => (tendsto_inf_right (ρ := σ)).eventually h

theorem Locally.stop (hx : Locally l p x) (σ : Tₜ) : Locally l p (stopₜ σ x) :=
  Filter.Eventually.mono ((tendsto_inf_right (ρ := σ)).eventually hx) fun τ h => by
    rwa [stop_stop (σ := τ) (τ := σ) (x := x)]

/-- What holds locally is stable. -/
theorem isStable_locally (p : Xₜ → Prop) : IsStable (Locally l p) :=
  fun _ hx σ => hx.stop σ

theorem LocallyEq.stop (h : LocallyEq l x y) (σ : Tₜ) : LocallyEq l (stopₜ σ x) (stopₜ σ y) :=
  Filter.Eventually.mono ((tendsto_inf_right (ρ := σ)).eventually h) fun τ e => by
    rwa [stop_stop (σ := τ) (τ := σ) (x := x), stop_stop (σ := τ) (τ := σ) (x := y)]

/-- The restriction of germs. -/
noncomputable def qstop (σ : Tₜ) : QGerm l M → QGerm l M :=
  Quotient.map (stopₜ σ) fun _ _ h => h.stop σ

@[simp] theorem qstop_mk (σ : Tₜ) (x : Xₜ) : qstop σ (mk l x) = mk l (stopₜ σ x) :=
  rfl

@[simp] theorem qstop_top (g : QGerm l M) : qstop ⊤ g = g := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  rw [qstop_mk, stop_top (x := x)]

@[simp] theorem qstop_qstop (σ τ : Tₜ) (g : QGerm l M) : qstop σ (qstop τ g) = qstop (σ ⊓ τ) g := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  rw [qstop_mk, qstop_mk, qstop_mk, stop_stop (σ := σ) (τ := τ) (x := x)]

theorem qmap_qstop (hf : IsNatural f) (σ : Tₜ) (g : QGerm l M) :
    qmap hf (qstop σ g) = qstop σ (qmap hf g) := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  rw [qstop_mk, qmap_mk, qmap_mk, qstop_mk, hf σ x]

/-! ## Axioms: transitivity -/

/-- What holds for `τ ⊓ σ` for small `τ`, for small `σ`, holds for small restrictions. -/
theorem eventually_of_eventually_inf {r : Tₜ → Prop} :
    (∀ᶠ σ in Fₜ, ∀ᶠ τ in Fₜ, r (τ ⊓ σ)) → ∀ᶠ τ in Fₜ, r τ := by
  intro h
  obtain ⟨s, hs, h⟩ := Filter.eventually_smallSets.1 h
  obtain ⟨t, ht, h'⟩ := Filter.eventually_smallSets.1 (h s Set.Subset.rfl)
  refine Filter.eventually_smallSets.2 ⟨t ∩ s, Filter.inter_mem ht hs, fun τ hτ => ?_⟩
  have e : τ ⊓ s = τ := inf_eq_left.2 (hτ.trans Set.inter_subset_right)
  simpa only [e] using h' τ (hτ.trans Set.inter_subset_left)

/-! ## Derived: transitivity -/

theorem eventually_eventually_inf {r : Tₜ → Prop} :
    (∀ᶠ σ in Fₜ, ∀ᶠ τ in Fₜ, r (τ ⊓ σ)) ↔ ∀ᶠ τ in Fₜ, r τ :=
  ⟨eventually_of_eventually_inf, eventually_inf_of_eventually⟩

/-- What holds locally locally holds locally. No stability is needed. -/
theorem locally_locally : Locally l (Locally l p) x ↔ Locally l p x := by
  refine Iff.trans ?_ (eventually_eventually_inf (r := fun ρ => p (stopₜ ρ x)))
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun σ => ?_)
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun τ => ?_)
  rw [stop_stop (σ := τ) (τ := σ) (x := x)]

/-- Induction: if `p` implies that `q` holds locally, so does `p` locally. -/
theorem locally_induction (h : ∀ x, p x → Locally l q x) (hx : Locally l p x) : Locally l q x :=
  locally_locally.1 (hx.mono h)

/-- What holds locally is local. -/
theorem isLocal_locally (p : Xₜ → Prop) : IsLocal l (Locally l p) :=
  fun _ hx => locally_locally.1 hx

/-- Separation up to local equality: local equality is local. -/
theorem locallyEq_of_eventually (h : ∀ᶠ σ in Fₜ, LocallyEq l (stopₜ σ x) (stopₜ σ y)) :
    LocallyEq l x y :=
  eventually_of_eventually_inf (r := fun ρ => stopₜ ρ x = stopₜ ρ y) <|
    Filter.Eventually.mono h fun σ hσ => Filter.Eventually.mono hσ fun τ e => by
      rwa [stop_stop (σ := τ) (τ := σ) (x := x), stop_stop (σ := τ) (τ := σ) (x := y)] at e

theorem locallyEq_iff_eventually :
    LocallyEq l x y ↔ ∀ᶠ σ in Fₜ, LocallyEq l (stopₜ σ x) (stopₜ σ y) :=
  ⟨fun h => Filter.Eventually.of_forall fun σ => h.stop σ, locallyEq_of_eventually⟩

/-- The germs are separated: germs with eventually equal restrictions are equal. -/
theorem eq_of_eventually_qstop_eq {g g' : QGerm l M} (h : ∀ᶠ σ in Fₜ, qstop σ g = qstop σ g') :
    g = g' := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  obtain ⟨y, rfl⟩ := mk_surjective g'
  refine mk_eq_mk.2 (locallyEq_of_eventually (Filter.Eventually.mono h fun σ e => ?_))
  rwa [qstop_mk, qstop_mk, mk_eq_mk] at e

/-! ## Addition: the germs are Mathlib's -/

/-- Local equality along `l.smallSets` is eventual equality along `l`. -/
theorem locallyEq_iff_eventuallyEq : LocallyEq l x y ↔ x =ᶠ[l] y := by
  constructor
  · intro h
    obtain ⟨s, hs, h⟩ := Filter.eventually_smallSets.1 h
    filter_upwards [hs] with a ha
    simpa only [Set.indicator_of_mem ha] using congrFun (h s Set.Subset.rfl) a
  · intro h
    exact Filter.eventually_smallSets.2
      ⟨_, h, fun _ ht => Set.indicator_congr fun _ ha => ht ha⟩

/-- The germs of the template are Mathlib's germs. -/
def qgermEquiv : QGerm l M ≃ Filter.Germ l M :=
  Quotient.congr (Equiv.refl _) fun _ _ => locallyEq_iff_eventuallyEq

@[simp] theorem qgermEquiv_mk (x : α → M) : qgermEquiv (mk l x) = (x : Filter.Germ l M) :=
  rfl

end StructureTemplate.Examples.IndicatorGerm
