import Mathlib.Order.Nucleus

/-!
# API template: nucleus (a localization operator)

An operator `jₜ` on a complete lattice of properties (predicates `X → Prop`, sets `Set X`, the
elements of a frame), read "locally": `jₜ p` is the property "`p` holds locally". Its laws are those
of a nucleus: it is monotone, inflationary (`p ≤ jₜ p`), preserves meets
(`jₜ (p ⊓ q) = jₜ p ⊓ jₜ q`) and is idempotent (`jₜ (jₜ p) = jₜ p`), the last two possibly only for
the *stable* properties (`Stableₜ`: for processes, the properties preserved by stopping). What they
give is one "locally" API for every property at once, instead of one per property: the local
properties (`IsLocal p`, `jₜ p ≤ p`) are closed under meets, `jₜ p` is the least local property
above `p`, the induction principles (`locally_induction`, `locally_induction₂`), and Mathlib's
`ClosureOperator` and `Nucleus`.

The blocks: locally (monotone and inflationary), meets, stability (the stable properties are closed
under `⊓` and `jₜ`) and idempotence. Idempotence comes last because it is the expensive law: for
processes it needs a right-continuous filtration and a diagonal extraction of localizing sequences
(LocalScheme's `LocalizingSystem.exists_le_diag`), and the hypotheses it needs then stay out of the
rest of the API. Monotone, inflationary and idempotent make a closure operator
(`toClosureOperator`), and with meets a nucleus (`toNucleus`; `stableNucleus` on the stable
properties).

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of the signature by the family's context (`variable`s), and
   point the local notations at the family's types and operations. For Mathlib's local properties
   of processes: `local notation "Predₜ" => (ι → Ω → E) → Prop`,
   `local notation "jₜ" => fun (p : (ι → Ω → E) → Prop) X => ProbabilityTheory.Locally p 𝓕 X P`,
   `local notation "Stableₜ" => (ProbabilityTheory.IsStable 𝓕 : ((ι → Ω → E) → Prop) → Prop)`
   (the ascription fixes `E`, which `IsStable 𝓕` leaves open). A family whose laws hold for every
   property takes `local notation "Stableₜ" => fun _ => True`. Declare the variables before the
   notations that name them: a local notation can name a section variable declared above it, not
   one declared below it. In a `variable` line, write the type out (`variable {p q r :
   (ι → Ω → E) → Prop}`): a `variable` command elaborates a local notation that names section
   variables to `sorry`, without an error.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. For predicates, `p ≤ q` is `∀ x, p x → q x` and
   `p ⊓ q` is `fun x => p x ∧ q x` up to unfolding: a law stated pointwise by the family
   (`Locally.mono (hpq : ∀ X, p X → q X) (hpX : Locally p 𝓕 X P) : Locally q 𝓕 X P`) proves the
   template's in one line (`fun X hX => hX.mono h`), and an `iff` gives an equality by `funext` and
   `propext`. The derived proofs pass arguments to the axioms by name (`locally_mono (h := h)`), so
   an extra explicit argument of the family's theorems does not break them, and rewrite with `rw`:
   a notation that is a `fun` (`jₜ` above) leaves beta-redexes in the statements, which `rw` matches
   and `simp` does not. Drop the blocks that do not apply: a closure operator has no meets block.
4. **Rename** to the family's conventions. The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** The properties live in `Type` here; use the family's universes.
* **Hypotheses.** The stability hypotheses are those of LocalScheme's localization and of Mathlib's
  `ProbabilityTheory.Locally` (meets and idempotence); put them where the family needs them:
  `RingHom.locally_of` needs `RespectsIso P` already for `p ≤ jₜ p`, and a nucleus needs none (drop
  them, or take `Stableₜ` to be `fun _ => True`). Add the hypotheses the family needs otherwise to
  the signature, as `variable`s; those of the expensive law (a right-continuous filtration, a finite
  measure) just before its block, so that the rest of the API does not carry them.
* **Parameters.** When the operator depends on parameters that a property does not determine (the
  filtration and the measure of `Locally p 𝓕 X P`), the definitions take them explicitly
  (`variable (𝓕 P) in`), as `IsStable 𝓕` does: `IsLocal 𝓕 P p`, `toNucleus 𝓕 P h`.
* **Points.** The derived statements are inequalities between properties; the family's users want
  them at a point (`Locally p 𝓕 X P`). Apply them to the point (`locally_induction hq h X hX`), or
  state the pointwise forms.
* **Order.** The properties form a complete lattice here. A family with only meets takes a
  `SemilatticeInf` and drops `isLocal_sInf`, `isLocal_iInf`, `locally_sup_le` and its neighbours.
  `RingHom.Locally` acts on predicates of ring homomorphisms between any two rings, a type
  (`∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop`) with no lattice instance: state
  the order by hand, or work in the lattice `(R →+* S) → Prop` of one pair of rings when the
  operator stays there.
* **Where the operator comes from.** When "locally" is defined from covers or from a filter of
  restrictions (templates `Sheaf` and `Germ`), these laws follow from the laws there; the operator
  is the part of the structure that every property shares.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.

## Cases

* Mathlib's `Nucleus` on a frame (every element stable), and `ClosureOperator` (no meets block,
  every element stable).
* Mathlib's `ProbabilityTheory.Locally` and `ProbabilityTheory.IsStable`: `Locally.mono`,
  `Locally.of_prop`, `IsStable.locally_locally_iff`, `IsStable.locally_and_iff`, `IsStable.and`,
  `IsStable.locally`, `IsStable.locally_induction`, `IsStable.locally_induction₂` (example
  `Examples/ProbabilityLocally.lean`).
* Mathlib's `RingHom.Locally`: `RingHom.locally_of`, `RingHom.locally_of_locally`.
* LocalScheme's `localization` and `IsStable`: `localization_mono`, `subset_localization`,
  `localization_localization`, `localization_inter`, `IsStable.inter`, `IsStable.localization`,
  `IsLocal`, `isLeast_localization`, `subset_localization_iff`.
-/

namespace StructureTemplate.Nucleus

/-! ## Signature -/

/-- The properties: predicates, sets, the elements of a frame. -/
axiom TPred : Type
/-- The properties form a complete lattice (`p ≤ q`: `p` implies `q`; `p ⊓ q`: both). -/
axiom instCompleteLattice : CompleteLattice TPred

noncomputable instance : CompleteLattice TPred := instCompleteLattice

/-- The operator: `tlocally p` is "`p` holds locally". -/
axiom tlocally : TPred → TPred
/-- The stable properties, those for which the laws hold (all of them for a nucleus). -/
axiom TStable : TPred → Prop

local notation "Predₜ" => TPred
local notation "jₜ" => tlocally
local notation "Stableₜ" => TStable

/-! ## Axioms: locally -/

/-- A property that holds holds locally. -/
axiom le_locally (p : Predₜ) : p ≤ jₜ p

/-- A consequence of `p` holds locally where `p` does. -/
axiom locally_mono {p q : Predₜ} (h : p ≤ q) : jₜ p ≤ jₜ q

variable {p q r : Predₜ}

/-! ## Derived: locally -/

theorem locally_monotone : Monotone jₜ := fun _ _ h => locally_mono (h := h)

/-- `p` is local: it holds wherever it holds locally (LocalScheme's `IsLocal`, the closed elements
of a closure operator). -/
def IsLocal (p : Predₜ) : Prop :=
  jₜ p ≤ p

theorem IsLocal.locally_eq (hp : IsLocal p) : jₜ p = p :=
  le_antisymm hp (le_locally (p := p))

theorem isLocal_iff_locally_eq : IsLocal p ↔ jₜ p = p :=
  ⟨IsLocal.locally_eq, fun h => h.le⟩

/-- A local property holds where a property below it holds locally. -/
theorem IsLocal.le_iff (hq : IsLocal q) : p ≤ q ↔ jₜ p ≤ q :=
  ⟨fun h => (locally_mono (h := h)).trans hq, fun h => (le_locally (p := p)).trans h⟩

theorem IsLocal.locally_le (hq : IsLocal q) (h : p ≤ q) : jₜ p ≤ q :=
  hq.le_iff.1 h

/-- A local property between `p` and `jₜ p` is `jₜ p`. -/
theorem locally_eq_of_le_of_le (hq : IsLocal q) (h₁ : p ≤ q) (h₂ : q ≤ jₜ p) : jₜ p = q :=
  le_antisymm (hq.locally_le h₁) h₂

@[simp] theorem locally_top : jₜ ⊤ = ⊤ :=
  top_unique (le_locally (p := ⊤))

theorem isLocal_top : IsLocal (⊤ : Predₜ) :=
  le_top

theorem IsLocal.inf (hp : IsLocal p) (hq : IsLocal q) : IsLocal (p ⊓ q) :=
  le_inf ((locally_mono (h := inf_le_left)).trans hp) ((locally_mono (h := inf_le_right)).trans hq)

theorem isLocal_sInf {s : Set Predₜ} (hs : ∀ p ∈ s, IsLocal p) : IsLocal (sInf s) :=
  le_sInf fun p hp => (locally_mono (h := sInf_le hp)).trans (hs p hp)

theorem isLocal_iInf {κ : Sort*} {p : κ → Predₜ} (hp : ∀ i, IsLocal (p i)) :
    IsLocal (⨅ i, p i) :=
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
axiom locally_inf {p q : Predₜ} (hp : Stableₜ p) (hq : Stableₜ q) : jₜ (p ⊓ q) = jₜ p ⊓ jₜ q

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
theorem IsLocal.locally_inf_eq (hr : IsLocal r) (hp : Stableₜ p) (hr' : Stableₜ r) :
    jₜ (p ⊓ r) = jₜ p ⊓ r := by
  rw [locally_inf (hp := hp) (hq := hr'), hr.locally_eq]

/-! ## Axioms: stability -/

axiom stable_inf {p q : Predₜ} (hp : Stableₜ p) (hq : Stableₜ q) : Stableₜ (p ⊓ q)

/-- The localization of a stable property is stable. -/
axiom stable_locally {p : Predₜ} (hp : Stableₜ p) : Stableₜ (jₜ p)

/-! ## Derived: stability -/

/-- The stable properties, a meet-semilattice. A definition, not an instance. -/
@[instance_reducible] noncomputable def stableSemilatticeInf :
    SemilatticeInf {p : Predₜ // Stableₜ p} :=
  Subtype.semilatticeInf fun _ _ hp hq => stable_inf (hp := hp) (hq := hq)

/-! ## Axioms: idempotence -/

/-- A stable property that holds locally locally holds locally. -/
axiom locally_locally {p : Predₜ} (hp : Stableₜ p) : jₜ (jₜ p) = jₜ p

/-! ## Derived: idempotence -/

/-- The localization of a stable property is local. -/
theorem isLocal_locally (hp : Stableₜ p) : IsLocal (jₜ p) :=
  (locally_locally (hp := hp)).le

/-- The bind lemma: `p` implies `q` locally if and only if `p` locally does. -/
theorem le_locally_iff (hq : Stableₜ q) : p ≤ jₜ q ↔ jₜ p ≤ jₜ q :=
  (isLocal_locally hq).le_iff

/-- Induction: if `p` implies that `q` holds locally, so does `p` locally. -/
theorem locally_induction (hq : Stableₜ q) (h : p ≤ jₜ q) : jₜ p ≤ jₜ q :=
  (le_locally_iff hq).1 h

/-- `jₜ p` is the least local property above `p`. -/
theorem isLeast_locally (hp : Stableₜ p) : IsLeast {q | IsLocal q ∧ p ≤ q} (jₜ p) :=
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

/-- `jₜ` as a closure operator, when every property is stable. (`noncomputable` because the
template's operations are axioms; a family whose operations compute drops it.) -/
noncomputable def toClosureOperator (h : ∀ p, Stableₜ p) : ClosureOperator Predₜ :=
  ClosureOperator.mk' jₜ locally_monotone (fun p => le_locally (p := p))
    fun p => (locally_locally (hp := h p)).le

@[simp] theorem toClosureOperator_apply (h : ∀ p, Stableₜ p) (p : Predₜ) :
    toClosureOperator h p = jₜ p :=
  rfl

/-- `jₜ` as a nucleus, when every property is stable. -/
noncomputable def toNucleus (h : ∀ p, Stableₜ p) : Nucleus Predₜ where
  toFun := jₜ
  map_inf' p q := locally_inf (hp := h p) (hq := h q)
  idempotent' p := (locally_locally (hp := h p)).le
  le_apply' p := le_locally (p := p)

@[simp] theorem toNucleus_apply (h : ∀ p, Stableₜ p) (p : Predₜ) : toNucleus h p = jₜ p :=
  rfl

section

attribute [local instance] stableSemilatticeInf

/-- `jₜ` on the stable properties, a nucleus. -/
noncomputable def stableNucleus : Nucleus {p : Predₜ // Stableₜ p} where
  toFun p := ⟨jₜ p, stable_locally (hp := p.property)⟩
  map_inf' p q := Subtype.ext (locally_inf (hp := p.property) (hq := q.property))
  idempotent' p := (locally_locally (hp := p.property)).le
  le_apply' p := le_locally (p := p.val)

@[simp] theorem coe_stableNucleus_apply (p : {p : Predₜ // Stableₜ p}) :
    (stableNucleus p : Predₜ) = jₜ p :=
  rfl

end

end StructureTemplate.Nucleus
