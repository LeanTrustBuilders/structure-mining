import Mathlib.Order.Nucleus
import Mathlib.Probability.Process.LocalProperty

/-!
# Example: the nucleus template instantiated for `ProbabilityTheory.Locally`

Generated from `StructureTemplates/Nucleus.lean`: the properties are the predicates on processes
`ι → Ω → E`, the operator is `ProbabilityTheory.Locally` (with respect to a filtration `𝓕` and a
measure `P`), the stable properties are those of `ProbabilityTheory.IsStable 𝓕`, and the axioms are
Mathlib's lemmas (`Locally.of_prop`, `Locally.mono`, `IsStable.locally_and_iff`, `IsStable.and`,
`IsStable.locally`, `IsStable.locally_locally_iff`). The rest is the template's, with these
changes:

* the hypotheses of the expensive law, `IsStable.locally_locally_iff` (a densely ordered
  second-countable index, a finite measure, a right-continuous filtration), are variables declared
  just before its block, and `stable_inf`, which does not use the topology of the index, omits it;
* a predicate does not determine the filtration and the measure, so the definitions take them
  explicitly, as `IsStable` does: `IsLocal 𝓕 P p`, `toClosureOperator 𝓕 P h`, `toNucleus 𝓕 P h`,
  `stableNucleus 𝓕 P`;
* `locally_top` is not `simp`: its left side `jₜ ⊤` is a `fun`, a bad simp key;
* the `variable` line of the predicates writes their type out: a `variable` command elaborates a
  local notation that names section variables to `sorry`, silently.
-/

namespace StructureTemplate.Examples.ProbabilityLocally

open MeasureTheory

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {P : Measure Ω} [Zero E]

/-! ## Signature -/

local notation "Predₜ" => (ι → Ω → E) → Prop
local notation "jₜ" =>
  fun (p : (ι → Ω → E) → Prop) (X : ι → Ω → E) => ProbabilityTheory.Locally p 𝓕 X P
local notation "Stableₜ" =>
  (ProbabilityTheory.IsStable 𝓕 : ((ι → Ω → E) → Prop) → Prop)

/-! ## Axioms: locally -/

/-- A property that holds holds locally. -/
theorem le_locally (p : Predₜ) : p ≤ jₜ p :=
  fun _ hX => ProbabilityTheory.Locally.of_prop hX

/-- A consequence of `p` holds locally where `p` does. -/
theorem locally_mono {p q : Predₜ} (h : p ≤ q) : jₜ p ≤ jₜ q :=
  fun _ hX => hX.mono h

variable {p q r : (ι → Ω → E) → Prop}

/-! ## Derived: locally -/

theorem locally_monotone : Monotone jₜ := fun _ _ h => locally_mono (h := h)

variable (𝓕 P) in
/-- `p` is local: it holds wherever it holds locally (LocalScheme's `IsLocal`, the closed elements
of a closure operator). -/
def IsLocal (p : Predₜ) : Prop :=
  jₜ p ≤ p

theorem IsLocal.locally_eq (hp : IsLocal 𝓕 P p) : jₜ p = p :=
  le_antisymm hp (le_locally (p := p))

theorem isLocal_iff_locally_eq : IsLocal 𝓕 P p ↔ jₜ p = p :=
  ⟨IsLocal.locally_eq, fun h => h.le⟩

/-- A local property holds where a property below it holds locally. -/
theorem IsLocal.le_iff (hq : IsLocal 𝓕 P q) : p ≤ q ↔ jₜ p ≤ q :=
  ⟨fun h => (locally_mono (h := h)).trans hq, fun h => (le_locally (p := p)).trans h⟩

theorem IsLocal.locally_le (hq : IsLocal 𝓕 P q) (h : p ≤ q) : jₜ p ≤ q :=
  hq.le_iff.1 h

/-- A local property between `p` and `jₜ p` is `jₜ p`. -/
theorem locally_eq_of_le_of_le (hq : IsLocal 𝓕 P q) (h₁ : p ≤ q) (h₂ : q ≤ jₜ p) : jₜ p = q :=
  le_antisymm (hq.locally_le h₁) h₂

theorem locally_top : jₜ ⊤ = ⊤ :=
  top_unique (le_locally (p := ⊤))

theorem isLocal_top : IsLocal 𝓕 P (⊤ : Predₜ) :=
  le_top

theorem IsLocal.inf (hp : IsLocal 𝓕 P p) (hq : IsLocal 𝓕 P q) : IsLocal 𝓕 P (p ⊓ q) :=
  le_inf ((locally_mono (h := inf_le_left)).trans hp) ((locally_mono (h := inf_le_right)).trans hq)

theorem isLocal_sInf {s : Set Predₜ} (hs : ∀ p ∈ s, IsLocal 𝓕 P p) : IsLocal 𝓕 P (sInf s) :=
  le_sInf fun p hp => (locally_mono (h := sInf_le hp)).trans (hs p hp)

theorem isLocal_iInf {κ : Sort*} {p : κ → Predₜ} (hp : ∀ i, IsLocal 𝓕 P (p i)) :
    IsLocal 𝓕 P (⨅ i, p i) :=
  le_iInf fun i => (locally_mono (h := iInf_le p i)).trans (hp i)

theorem locally_inf_le (p q : Predₜ) : jₜ (p ⊓ q) ≤ jₜ p ⊓ jₜ q :=
  le_inf (locally_mono (h := inf_le_left)) (locally_mono (h := inf_le_right))

theorem locally_sup_le (p q : Predₜ) : jₜ p ⊔ jₜ q ≤ jₜ (p ⊔ q) :=
  sup_le (locally_mono (h := le_sup_left)) (locally_mono (h := le_sup_right))

theorem locally_iInf_le {κ : Sort*} (p : κ → Predₜ) : jₜ (⨅ i, p i) ≤ ⨅ i, jₜ (p i) :=
  le_iInf fun i => locally_mono (h := iInf_le p i)

theorem iSup_locally_le {κ : Sort*} (p : κ → Predₜ) : ⨆ i, jₜ (p i) ≤ jₜ (⨆ i, p i) :=
  iSup_le fun i => locally_mono (h := le_iSup p i)

/-! ## Axioms: meets -/

/-- Two stable properties hold locally together if and only if each does. -/
theorem locally_inf {p q : Predₜ} (hp : Stableₜ p) (hq : Stableₜ q) :
    jₜ (p ⊓ q) = jₜ p ⊓ jₜ q :=
  funext fun _ => propext (hp.locally_and_iff hq)

/-! ## Derived: meets -/

/-- The pointwise form of `locally_inf`: `r` implies that `p ⊓ q` holds locally if and only if it
implies that `p` and `q` do. -/
theorem le_locally_inf_iff (hp : Stableₜ p) (hq : Stableₜ q) :
    r ≤ jₜ (p ⊓ q) ↔ r ≤ jₜ p ∧ r ≤ jₜ q := by
  rw [locally_inf (hp := hp) (hq := hq), le_inf_iff]

theorem inf_locally_le (hp : Stableₜ p) (hq : Stableₜ q) : p ⊓ jₜ q ≤ jₜ (p ⊓ q) := by
  rw [locally_inf (hp := hp) (hq := hq)]
  exact inf_le_inf_right _ (le_locally (p := p))

/-- Meeting with a stable local property commutes with `jₜ`. -/
theorem IsLocal.locally_inf_eq (hr : IsLocal 𝓕 P r) (hp : Stableₜ p) (hr' : Stableₜ r) :
    jₜ (p ⊓ r) = jₜ p ⊓ r := by
  rw [locally_inf (hp := hp) (hq := hr'), hr.locally_eq]

/-! ## Axioms: stability -/

omit [TopologicalSpace ι] [OrderTopology ι] in
theorem stable_inf {p q : Predₜ} (hp : Stableₜ p) (hq : Stableₜ q) : Stableₜ (p ⊓ q) :=
  hp.and hq

/-- The localization of a stable property is stable. -/
theorem stable_locally {p : Predₜ} (hp : Stableₜ p) : Stableₜ (jₜ p) :=
  hp.locally

/-! ## Derived: stability -/

/-- The stable properties, a meet-semilattice. A definition, not an instance. -/
@[instance_reducible] noncomputable def stableSemilatticeInf :
    SemilatticeInf {p : Predₜ // Stableₜ p} :=
  Subtype.semilatticeInf fun _ _ hp hq => stable_inf (hp := hp) (hq := hq)

variable [DenselyOrdered ι] [NoMaxOrder ι] [SecondCountableTopology ι] [IsFiniteMeasure P]
  [Filtration.IsRightContinuous 𝓕]

/-! ## Axioms: idempotence -/

/-- A stable property that holds locally locally holds locally. -/
theorem locally_locally {p : Predₜ} (hp : Stableₜ p) : jₜ (jₜ p) = jₜ p :=
  funext fun _ => propext hp.locally_locally_iff

/-! ## Derived: idempotence -/

/-- The localization of a stable property is local. -/
theorem isLocal_locally (hp : Stableₜ p) : IsLocal 𝓕 P (jₜ p) :=
  (locally_locally (hp := hp)).le

/-- The bind lemma: `p` implies `q` locally if and only if `p` locally does. -/
theorem le_locally_iff (hq : Stableₜ q) : p ≤ jₜ q ↔ jₜ p ≤ jₜ q :=
  (isLocal_locally hq).le_iff

/-- Induction: if `p` implies that `q` holds locally, so does `p` locally. -/
theorem locally_induction (hq : Stableₜ q) (h : p ≤ jₜ q) : jₜ p ≤ jₜ q :=
  (le_locally_iff hq).1 h

/-- `jₜ p` is the least local property above `p`. -/
theorem isLeast_locally (hp : Stableₜ p) : IsLeast {q | IsLocal 𝓕 P q ∧ p ≤ q} (jₜ p) :=
  ⟨⟨isLocal_locally hp, le_locally (p := p)⟩, fun _ ⟨hq, hpq⟩ => hq.locally_le hpq⟩

/-- Induction with two hypotheses: if `p` and `q` imply that `r` holds locally, so do `p` locally
and `q` locally. -/
theorem locally_induction₂ (hp : Stableₜ p) (hq : Stableₜ q) (hr : Stableₜ r)
    (h : p ⊓ q ≤ jₜ r) : jₜ p ⊓ jₜ q ≤ jₜ r := by
  rw [← locally_inf (hp := hp) (hq := hq)]
  exact locally_induction hr h

theorem locally_inf_locally (hp : Stableₜ p) (hq : Stableₜ q) :
    jₜ (p ⊓ jₜ q) = jₜ p ⊓ jₜ q := by
  rw [locally_inf (hp := hp) (hq := stable_locally (hp := hq)), locally_locally (hp := hq)]

variable (𝓕 P) in
/-- `jₜ` as a closure operator, when every property is stable. (`noncomputable` because the
template's operations are axioms; a family whose operations compute drops it.) -/
noncomputable def toClosureOperator (h : ∀ p, Stableₜ p) : ClosureOperator Predₜ :=
  ClosureOperator.mk' jₜ locally_monotone (fun p => le_locally (p := p))
    fun p => (locally_locally (hp := h p)).le

@[simp] theorem toClosureOperator_apply (h : ∀ p, Stableₜ p) (p : Predₜ) :
    toClosureOperator 𝓕 P h p = jₜ p :=
  rfl

variable (𝓕 P) in
/-- `jₜ` as a nucleus, when every property is stable. -/
noncomputable def toNucleus (h : ∀ p, Stableₜ p) : Nucleus Predₜ where
  toFun := jₜ
  map_inf' p q := locally_inf (hp := h p) (hq := h q)
  idempotent' p := (locally_locally (hp := h p)).le
  le_apply' p := le_locally (p := p)

@[simp] theorem toNucleus_apply (h : ∀ p, Stableₜ p) (p : Predₜ) :
    toNucleus 𝓕 P h p = jₜ p :=
  rfl

section

attribute [local instance] stableSemilatticeInf

variable (𝓕 P) in
/-- `jₜ` on the stable properties, a nucleus. -/
noncomputable def stableNucleus : Nucleus {p : Predₜ // Stableₜ p} where
  toFun p := ⟨jₜ p, stable_locally (hp := p.property)⟩
  map_inf' p q := Subtype.ext (locally_inf (hp := p.property) (hq := q.property))
  idempotent' p := (locally_locally (hp := p.property)).le
  le_apply' p := le_locally (p := p.val)

@[simp] theorem coe_stableNucleus_apply (p : {p : Predₜ // Stableₜ p}) :
    (stableNucleus 𝓕 P p : Predₜ) = jₜ p :=
  rfl

end

end StructureTemplate.Examples.ProbabilityLocally
