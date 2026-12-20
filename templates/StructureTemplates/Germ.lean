import Mathlib.Order.Filter.Germ.Basic

/-!
# API template: filter of restrictions, germs

Objects `Xₜ` restricted along the elements of a meet-semilattice with top `Tₜ` (an action:
`stopₜ ⊤ x = x` and `stopₜ σ (stopₜ τ x) = stopₜ (σ ⊓ τ) x`), and a filter `Fₜ` on `Tₜ`, read "for
small enough restrictions": the localization filter of a family of stopping times, or `ae μ`, `𝓝 x`,
`atTop` through the filter of their small sets. Two laws make `Fₜ` a Grothendieck topology on `Tₜ`:
it is stable under pullback (`Tendsto (· ⊓ ρ) Fₜ Fₜ`), and transitive (what holds for `τ ⊓ σ` for
small `τ`, for small `σ`, holds for small restrictions). What they give is filter calculus for local
statements: "locally" (`Locally p x`, `p (stopₜ τ x)` for small `τ`) with monotonicity, conjunction
and idempotence; local equality (`LocallyEq x y`, `stopₜ τ x = stopₜ τ y` for small `τ`, as `=ᵐ[μ]`
or `=ᶠ[l]`), an equivalence preserved by the restrictions; and the germs `QGerm`, the objects up to
local equality (as `Filter.Germ` and `AEEqFun`), with the restrictions and the natural maps on them,
separated, and embedded in Mathlib's germs along `Fₜ` (`toGerm`).

The blocks: action (and what needs only a filter), pullback, and transitivity, last because it is
the expensive law: for stopping times it is a diagonal extraction of localizing sequences (it needs
a right-continuous filtration and an s-finite measure), and the hypotheses it needs then stay out of
the rest of the API.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of the signature by the family's context (`variable`s), and
   point the local notations at the family's types and operations. For functions restricted by
   indicators along a filter `l`: `local notation "Tₜ" => Set α`, `local notation "Xₜ" => α → M`,
   `local notation "stopₜ" => Set.indicator`, `local notation "Fₜ" => l.smallSets`. Declare the
   variables before the notations that name them: a local notation can name a section variable
   declared above it, not one declared below it. In a `variable` line, write the types out
   (`variable {x y z : α → M}`): a `variable` command elaborates a local notation that names section
   variables to `sorry`, without an error.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The derived proofs pass arguments to the axioms by name
   (`stop_stop (σ := σ) (τ := τ) (x := x)`), so an extra explicit argument of the family's theorems
   does not break them, and rewrite with `rw` rather than `simp`: a notation that is a `fun` leaves
   beta-redexes in the statements, which `rw` matches and `simp` does not (`beta_reduce` them in the
   family's proofs). Drop the blocks that do not apply.
4. **Rename** to the family's conventions. The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** The types live in `Type` here; use the family's universes.
* **Parameters.** When the filter depends on parameters that the objects do not determine (the
  filter `l` of `l.smallSets`, the localizing system `L` of `L.filter`), the definitions take them
  explicitly, as `Filter.Germ l β` and `f =ᶠ[l] g` do: `Locally l p x`, `LocallyEq l x y`,
  `QGerm l M`.
* **Hypotheses.** Add the hypotheses the family needs, to the signature or to single statements;
  those of the expensive law (a right-continuous filtration) just before its block, so that the
  rest of the API does not carry them. When the restrictions that matter are only some of them
  (LocalScheme's admissible times `L.IsTime`, the stopping times among the random times), the
  pullback law holds for those only: add the hypothesis to `tendsto_inf_right`, and use that small
  restrictions are admissible (`eventually_isTime`) where the proofs pull back.
* **Another "locally".** A family may define "locally" otherwise: LocalScheme's `Locally p x` asks
  for `p` along a localizing sequence. It agrees with this one for stable `p`
  (`IsStable.locally_iff_eventually`): state that equivalence and transfer. The two differ off
  stable properties: along sequences, `p x` gives `Locally p x` for every `p`, and conjunction needs
  stability; along the filter, the reverse.
* **Two types of objects.** Natural maps here are endomaps of `Xₜ` (negation, scaling, another
  restriction). Maps between two families of objects with restrictions along the same `Tₜ` (a
  process and its quadratic variation) need a second signature (`Yₜ`, its `stopₜ`) and the same
  statements across.
* **Separated families.** When local equality implies equality (a sheaf: template `Sheaf`), the
  germs are the objects themselves.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template (operations on germs from natural
  operations of two arguments, as `Filter.Germ` has); if it is general, it may belong in the
  template too.

## Cases

* Functions `α → M` restricted by `Set.indicator`, along `l.smallSets` for a filter `l` on `α`
  (example `Examples/IndicatorGerm.lean`): `Set.indicator_univ`, `Set.indicator_indicator`,
  `Filter.tendsto_smallSets_iff`, `Filter.eventually_smallSets`. Local equality is `=ᶠ[l]`, and the
  germs are `Filter.Germ l M`; with `l = ae μ`, `=ᵐ[μ]` and, on a.e. strongly measurable functions,
  `MeasureTheory.AEEqFun`; with `l = 𝓝 x`, the germs at `x`; with `l = atTop`, the germs at
  infinity.
* LocalScheme's localization filter (`LocalScheme.Unbundled.LocalizingSystem`): `stop_top`,
  `stop_stop`, `L.filter`, `tendsto_inf_right`, `eventually_eventually_inf`, `L.LocallyEq`,
  `locallyEq_of_eventually`, `IsStable.locally_locally`.
-/

namespace StructureTemplate.Germ

/-! ## Signature -/

/-- The restrictions: a meet-semilattice with a top (times, sets). -/
axiom TRes : Type
axiom instSemilatticeInf : SemilatticeInf TRes

noncomputable instance : SemilatticeInf TRes := instSemilatticeInf

axiom instOrderTop : OrderTop TRes

noncomputable instance : OrderTop TRes := instOrderTop

/-- The objects. -/
axiom TObj : Type
/-- `tstop τ x`: the restriction of `x` to `τ`. -/
axiom tstop : TRes → TObj → TObj
/-- The filter of small restrictions. -/
axiom tfilter : Filter TRes

local notation "Tₜ" => TRes
local notation "Xₜ" => TObj
local notation "stopₜ" => tstop
local notation "Fₜ" => tfilter

/-! ## Axioms: action -/

@[simp] axiom stop_top (x : Xₜ) : stopₜ ⊤ x = x

@[simp] axiom stop_stop (σ τ : Tₜ) (x : Xₜ) : stopₜ σ (stopₜ τ x) = stopₜ (σ ⊓ τ) x

variable {σ τ : Tₜ} {x y z : Xₜ} {p q : Xₜ → Prop} {f g : Xₜ → Xₜ}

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

/-- `p` holds locally at `x`: `p (stopₜ τ x)` for small `τ`. -/
def Locally (p : Xₜ → Prop) (x : Xₜ) : Prop :=
  ∀ᶠ τ in Fₜ, p (stopₜ τ x)

/-- `p` is local: it holds wherever it holds locally. -/
def IsLocal (p : Xₜ → Prop) : Prop :=
  ∀ x, Locally p x → p x

theorem Locally.mono (h : ∀ x, p x → q x) (hx : Locally p x) : Locally q x :=
  Filter.Eventually.mono hx fun _ => h _

/-- A stable property that holds holds locally. -/
theorem Locally.of_prop (hp : IsStable p) (hx : p x) : Locally p x :=
  Filter.Eventually.of_forall fun τ => hp x hx τ

theorem locally_and : Locally (fun x => p x ∧ q x) x ↔ Locally p x ∧ Locally q x :=
  Filter.eventually_and

theorem Locally.and (hp : Locally p x) (hq : Locally q x) : Locally (fun x => p x ∧ q x) x :=
  locally_and.2 ⟨hp, hq⟩

theorem IsLocal.and (hp : IsLocal p) (hq : IsLocal q) : IsLocal fun x => p x ∧ q x :=
  fun x hx => ⟨hp x (hx.mono fun _ h => h.1), hq x (hx.mono fun _ h => h.2)⟩

theorem IsLocal.locally_iff (hl : IsLocal p) (hs : IsStable p) : Locally p x ↔ p x :=
  ⟨hl x, Locally.of_prop hs⟩

/-- `x` and `y` are locally equal: their restrictions to small `τ` agree. This is
`(stopₜ · x) =ᶠ[Fₜ] (stopₜ · y)`. -/
def LocallyEq (x y : Xₜ) : Prop :=
  ∀ᶠ τ in Fₜ, stopₜ τ x = stopₜ τ y

@[refl] theorem LocallyEq.refl (x : Xₜ) : LocallyEq x x :=
  Filter.Eventually.of_forall fun _ => rfl

theorem LocallyEq.of_eq (h : x = y) : LocallyEq x y :=
  h ▸ LocallyEq.refl x

@[symm] theorem LocallyEq.symm (h : LocallyEq x y) : LocallyEq y x :=
  Filter.Eventually.mono h fun _ => Eq.symm

@[trans] theorem LocallyEq.trans (h : LocallyEq x y) (h' : LocallyEq y z) : LocallyEq x z :=
  Filter.Eventually.mono (Filter.Eventually.and h h') fun _ e => e.1.trans e.2

/-- What holds locally respects local equality. -/
theorem LocallyEq.locally_iff (h : LocallyEq x y) : Locally p x ↔ Locally p y :=
  Filter.eventually_congr (Filter.Eventually.mono h fun _ e => by rw [e])

/-- A stable local property respects local equality. -/
theorem IsLocal.congr (hl : IsLocal p) (hs : IsStable p) (h : LocallyEq x y) (hx : p x) : p y :=
  hl y (h.locally_iff.1 (Locally.of_prop hs hx))

theorem IsNatural.locallyEq (hf : IsNatural f) (h : LocallyEq x y) : LocallyEq (f x) (f y) :=
  Filter.Eventually.mono h fun τ e => by rw [← hf τ x, ← hf τ y, e]

/-- Local equality, as a setoid. -/
@[instance_reducible] def germSetoid : Setoid Xₜ :=
  ⟨LocallyEq, ⟨LocallyEq.refl, LocallyEq.symm, LocallyEq.trans⟩⟩

/-- The germs: the objects up to local equality. -/
abbrev QGerm : Type :=
  Quotient germSetoid

/-- The germ of an object. -/
def mk (x : Xₜ) : QGerm :=
  Quotient.mk _ x

theorem mk_eq_mk : mk x = mk y ↔ LocallyEq x y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem mk_surjective : Function.Surjective (mk : Xₜ → QGerm) :=
  Quotient.mk_surjective

/-- A natural map, on the germs. -/
def qmap (hf : IsNatural f) : QGerm → QGerm :=
  Quotient.map f fun _ _ h => hf.locallyEq h

@[simp] theorem qmap_mk (hf : IsNatural f) (x : Xₜ) : qmap hf (mk x) = mk (f x) :=
  rfl

/-- What holds locally, as a property of the germs. -/
def GermLocally (p : Xₜ → Prop) : QGerm → Prop :=
  Quotient.lift (Locally p) fun _ _ h => propext h.locally_iff

@[simp] theorem germLocally_mk (p : Xₜ → Prop) (x : Xₜ) : GermLocally p (mk x) ↔ Locally p x :=
  Iff.rfl

/-- A germ as a germ of Mathlib: the germ of `x` is the germ along `Fₜ` of `τ ↦ stopₜ τ x`. -/
noncomputable def toGerm : QGerm → Filter.Germ Fₜ Xₜ :=
  Quotient.lift (fun x => ((fun τ => stopₜ τ x : Tₜ → Xₜ) : Filter.Germ Fₜ Xₜ))
    fun _ _ h => Filter.Germ.coe_eq.2 h

@[simp] theorem toGerm_mk (x : Xₜ) :
    toGerm (mk x) = ((fun τ => stopₜ τ x : Tₜ → Xₜ) : Filter.Germ Fₜ Xₜ) :=
  rfl

theorem toGerm_injective : Function.Injective (toGerm : QGerm → Filter.Germ Fₜ Xₜ) := by
  intro g g' h
  obtain ⟨x, rfl⟩ := mk_surjective g
  obtain ⟨y, rfl⟩ := mk_surjective g'
  rw [toGerm_mk, toGerm_mk] at h
  exact mk_eq_mk.2 (Filter.Germ.coe_eq.1 h)

/-! ## Axioms: pullback -/

/-- `τ ⊓ ρ` is small when `τ` is: the pullback of a cover is a cover. -/
axiom tendsto_inf_right (ρ : Tₜ) : Filter.Tendsto (· ⊓ ρ) Fₜ Fₜ

/-! ## Derived: pullback -/

theorem tendsto_inf_left (ρ : Tₜ) : Filter.Tendsto (ρ ⊓ ·) Fₜ Fₜ := by
  simpa only [inf_comm] using tendsto_inf_right (ρ := ρ)

/-- What holds for small restrictions holds for `τ ⊓ σ` for small `τ`, for every `σ`. -/
theorem eventually_inf_of_eventually {r : Tₜ → Prop} (h : ∀ᶠ τ in Fₜ, r τ) :
    ∀ᶠ σ in Fₜ, ∀ᶠ τ in Fₜ, r (τ ⊓ σ) :=
  Filter.Eventually.of_forall fun σ => (tendsto_inf_right (ρ := σ)).eventually h

theorem Locally.stop (hx : Locally p x) (σ : Tₜ) : Locally p (stopₜ σ x) :=
  Filter.Eventually.mono ((tendsto_inf_right (ρ := σ)).eventually hx) fun τ h => by
    rwa [stop_stop (σ := τ) (τ := σ) (x := x)]

/-- What holds locally is stable. -/
theorem isStable_locally (p : Xₜ → Prop) : IsStable (Locally p) :=
  fun _ hx σ => hx.stop σ

theorem LocallyEq.stop (h : LocallyEq x y) (σ : Tₜ) : LocallyEq (stopₜ σ x) (stopₜ σ y) :=
  Filter.Eventually.mono ((tendsto_inf_right (ρ := σ)).eventually h) fun τ e => by
    rwa [stop_stop (σ := τ) (τ := σ) (x := x), stop_stop (σ := τ) (τ := σ) (x := y)]

/-- The restriction of germs. -/
noncomputable def qstop (σ : Tₜ) : QGerm → QGerm :=
  Quotient.map (stopₜ σ) fun _ _ h => h.stop σ

@[simp] theorem qstop_mk (σ : Tₜ) (x : Xₜ) : qstop σ (mk x) = mk (stopₜ σ x) :=
  rfl

@[simp] theorem qstop_top (g : QGerm) : qstop ⊤ g = g := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  rw [qstop_mk, stop_top (x := x)]

@[simp] theorem qstop_qstop (σ τ : Tₜ) (g : QGerm) : qstop σ (qstop τ g) = qstop (σ ⊓ τ) g := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  rw [qstop_mk, qstop_mk, qstop_mk, stop_stop (σ := σ) (τ := τ) (x := x)]

theorem qmap_qstop (hf : IsNatural f) (σ : Tₜ) (g : QGerm) :
    qmap hf (qstop σ g) = qstop σ (qmap hf g) := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  rw [qstop_mk, qmap_mk, qmap_mk, qstop_mk, hf σ x]

/-! ## Axioms: transitivity -/

/-- What holds for `τ ⊓ σ` for small `τ`, for small `σ`, holds for small restrictions. -/
axiom eventually_of_eventually_inf {r : Tₜ → Prop} :
    (∀ᶠ σ in Fₜ, ∀ᶠ τ in Fₜ, r (τ ⊓ σ)) → ∀ᶠ τ in Fₜ, r τ

/-! ## Derived: transitivity -/

theorem eventually_eventually_inf {r : Tₜ → Prop} :
    (∀ᶠ σ in Fₜ, ∀ᶠ τ in Fₜ, r (τ ⊓ σ)) ↔ ∀ᶠ τ in Fₜ, r τ :=
  ⟨eventually_of_eventually_inf, eventually_inf_of_eventually⟩

/-- What holds locally locally holds locally. No stability is needed. -/
theorem locally_locally : Locally (Locally p) x ↔ Locally p x := by
  refine Iff.trans ?_ (eventually_eventually_inf (r := fun ρ => p (stopₜ ρ x)))
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun σ => ?_)
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun τ => ?_)
  rw [stop_stop (σ := τ) (τ := σ) (x := x)]

/-- Induction: if `p` implies that `q` holds locally, so does `p` locally. -/
theorem locally_induction (h : ∀ x, p x → Locally q x) (hx : Locally p x) : Locally q x :=
  locally_locally.1 (hx.mono h)

/-- What holds locally is local. -/
theorem isLocal_locally (p : Xₜ → Prop) : IsLocal (Locally p) :=
  fun _ hx => locally_locally.1 hx

/-- Separation up to local equality: local equality is local. -/
theorem locallyEq_of_eventually (h : ∀ᶠ σ in Fₜ, LocallyEq (stopₜ σ x) (stopₜ σ y)) :
    LocallyEq x y :=
  eventually_of_eventually_inf (r := fun ρ => stopₜ ρ x = stopₜ ρ y) <|
    Filter.Eventually.mono h fun σ hσ => Filter.Eventually.mono hσ fun τ e => by
      rwa [stop_stop (σ := τ) (τ := σ) (x := x), stop_stop (σ := τ) (τ := σ) (x := y)] at e

theorem locallyEq_iff_eventually :
    LocallyEq x y ↔ ∀ᶠ σ in Fₜ, LocallyEq (stopₜ σ x) (stopₜ σ y) :=
  ⟨fun h => Filter.Eventually.of_forall fun σ => h.stop σ, locallyEq_of_eventually⟩

/-- The germs are separated: germs with eventually equal restrictions are equal. -/
theorem eq_of_eventually_qstop_eq {g g' : QGerm} (h : ∀ᶠ σ in Fₜ, qstop σ g = qstop σ g') :
    g = g' := by
  obtain ⟨x, rfl⟩ := mk_surjective g
  obtain ⟨y, rfl⟩ := mk_surjective g'
  refine mk_eq_mk.2 (locallyEq_of_eventually (Filter.Eventually.mono h fun σ e => ?_))
  rwa [qstop_mk, qstop_mk, mk_eq_mk] at e

end StructureTemplate.Germ
