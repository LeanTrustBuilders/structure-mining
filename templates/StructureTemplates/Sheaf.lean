import Mathlib.Data.Set.Image
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Tactic.Choose

/-!
# API template: site and sheaf, on an order

Objects `Xₜ` restricted along the elements of a meet-semilattice with top `Tₜ` (an action:
`stopₜ ⊤ x = x` and `stopₜ σ (stopₜ τ x) = stopₜ (σ ⊓ τ) x`), and covers: the sets `S` of
restrictions that cover (`Coverₜ S`), with the laws of a Grothendieck pretopology (the top alone
covers, the meets of two covers cover, and covers of the pieces of a cover make a cover, up to
refinement). The objects form a sheaf when they are separated (objects with the same restrictions to
the pieces of a cover are equal) and compatible families on a cover glue. What the laws give: the
properties defined locally (`Locally p x`, `p` holds for the restrictions of `x` to the pieces of a
cover; `IsLocal p`, `p` holds where it holds locally), with monotonicity, and conjunction and
idempotence for stable properties; where two natural maps agree is local; the glued object is unique
(`glue`); and a property has gluings if and only if it is local (`hasGluing_iff_isLocal`).

The blocks: action, covers, separation, gluing and transitivity, last because it is the expensive
law: for stopping times it is the diagonal extraction of localizing sequences, and the hypotheses it
needs then stay out of the rest of the API.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of the signature by the family's context (`variable`s), and
   point the local notations at the family's types and operations. For functions restricted to
   measurable sets by indicators, with the countable covers:
   `local notation "Tₜ" => {s : Set α // MeasurableSet s}` (a Boolean algebra),
   `local notation "Xₜ" => α → M`,
   `local notation "stopₜ" => fun (s : {s : Set α // MeasurableSet s}) f => Set.indicator s f`,
   and `Coverₜ` at a definition of the covers. Declare the variables before the notations that name
   them: a local notation can name a section variable declared above it, not one declared below
   it. In a `variable` line, write the types out (`variable {x y : α → M}`): a `variable` command
   elaborates a local notation that names section variables to `sorry`, without an error.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The derived proofs pass arguments to the axioms by name
   (`stop_stop (σ := σ) (τ := τ) (x := x)`), so an extra explicit argument of the family's theorems
   does not break them, and rewrite with `rw` rather than `simp`: a notation that is a `fun`
   (`stopₜ` restricting to a measurable set, `fun s f => Set.indicator s f`) leaves beta-redexes in
   the statements, which `rw` matches and `simp` does not (`beta_reduce` them in the family's
   proofs). Drop the blocks that do not apply: a separated presheaf has no gluing block.
4. **Rename** to the family's conventions. The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** The types live in `Type` here; use the family's universes.
* **Presheaves on an order.** Here the restrictions act on one type: `stopₜ τ x` is again an object
  (a stopped process, a function times an indicator), and covers cover the top. The other
  presentation is a presheaf on the order: a type `F U` of sections over each `U`, restrictions
  `restrict (h : V ≤ U) : F U → F V` with `restrict le_rfl x = x` and
  `restrict h₁ (restrict h₂ x) = restrict (h₁.trans h₂) x`, and covers of every `U` (open covers of
  an open set, `TopCat.Presheaf`). An action is the presheaf whose sections over `U` are the objects
  fixed by `stopₜ U`; a presheaf is an action only when sections extend from `V` to the top (by
  zero, by stopping). For a general presheaf, state the same laws with dependent sections.
* **Covers.** Covers here are sets of restrictions. A family covers when its range does
  (LocalScheme: `Coverₜ S` when `S` contains the terms of a localizing sequence). Covers closed
  downwards (sieves) are the sets of a filter: template `Germ`. Transitivity is stated up to
  refinement, as LocalScheme's `LocalizingSystem.exists_le_diag`: a family whose composite of covers
  covers proves it with the composite.
* **Parameters.** When the covers depend on parameters that the objects do not determine, the
  definitions take them explicitly (`Locally L p x`).
* **Hypotheses.** Add the hypotheses the family needs, to the signature or to single statements;
  those of the expensive law just before its block, so that the rest of the API does not carry them.
* **Two types of objects.** Natural maps here are endomaps of `Xₜ`. Maps between two families with
  restrictions along the same `Tₜ` (projections of a product of sheaves) need a second signature
  and the same statements across.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template (products of sheaves, local
  existence of unique solutions, LocalScheme's `locally_exists_iff`); if it is general, it may
  belong in the template too.

## Cases

* Functions `α → M` restricted to measurable sets by `Set.indicator`, with the countable covers
  (example `Examples/MeasurableCoverSheaf.lean`): `Set.indicator_univ`, `Set.indicator_indicator`.
  A.e. strong measurability is stable and local for these covers (`AEStronglyMeasurable.indicator`,
  `aestronglyMeasurable_iUnion_iff` with `aestronglyMeasurable_indicator_iff`); integrability is
  local only for finite covers (`IntegrableOn.union`).
* LocalScheme's `StoppableSet` with a `LocalizingSystem` (a set covers when it contains the terms of
  a localizing sequence): `stop_top`, `stop_stop`, `LocalizingSystem.const_top`,
  `LocalizingSystem.inf`, `LocalizingSystem.exists_le_diag`, `IsSeparated.eq_of_stop_eq`,
  `IsSheaf.exists_gluing` (a gluing along a monotone localizing sequence is a gluing here, by
  separation), `IsStable`, `localization`, `IsLocal`, `isLocal_setOf_eq`, `isSheaf_subtype_iff`.
* Mathlib, in the presheaf presentation: `TopCat.Presheaf.IsSheaf` with
  `TopCat.Sheaf.existsUnique_gluing` (open covers), `TopCat.LocalPredicate` (a stable local property
  of functions), `CategoryTheory.ObjectProperty.IsLocal` (local properties for a precoverage),
  `CategoryTheory.GrothendieckTopology`.
-/

namespace StructureTemplate.Sheaf

/-! ## Signature -/

/-- The restrictions: a meet-semilattice with a top (opens, sets, times). -/
axiom TRes : Type
axiom instSemilatticeInf : SemilatticeInf TRes

noncomputable instance : SemilatticeInf TRes := instSemilatticeInf

axiom instOrderTop : OrderTop TRes

noncomputable instance : OrderTop TRes := instOrderTop

/-- The objects. -/
axiom TObj : Type
/-- `tstop τ x`: the restriction of `x` to `τ`. -/
axiom tstop : TRes → TObj → TObj
/-- The covers: `TCover S` when the restrictions in `S` cover (the top). -/
axiom TCover : Set TRes → Prop

local notation "Tₜ" => TRes
local notation "Xₜ" => TObj
local notation "stopₜ" => tstop
local notation "Coverₜ" => TCover

/-! ## Axioms: action -/

@[simp] axiom stop_top (x : Xₜ) : stopₜ ⊤ x = x

@[simp] axiom stop_stop (σ τ : Tₜ) (x : Xₜ) : stopₜ σ (stopₜ τ x) = stopₜ (σ ⊓ τ) x

variable {σ τ : Tₜ} {S : Set Tₜ} {x y : Xₜ} {p q : Xₜ → Prop} {f g : Xₜ → Xₜ}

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
axiom cover_top : Coverₜ ({⊤} : Set Tₜ)

/-- The meets of the pieces of two covers cover. -/
axiom cover_inf {S S' : Set Tₜ} (hS : Coverₜ S) (hS' : Coverₜ S') :
    Coverₜ (Set.image2 (· ⊓ ·) S S')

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
axiom eq_of_stop_eq {S : Set Tₜ} (hS : Coverₜ S) {x y : Xₜ}
    (h : ∀ τ ∈ S, stopₜ τ x = stopₜ τ y) : x = y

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
axiom exists_gluing {S : Set Tₜ} (hS : Coverₜ S) (x : Tₜ → Xₜ)
    (hx : ∀ σ ∈ S, ∀ τ ∈ S, stopₜ (σ ⊓ τ) (x σ) = stopₜ (σ ⊓ τ) (x τ)) :
    ∃ y, ∀ τ ∈ S, stopₜ τ y = stopₜ τ (x τ)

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
axiom cover_trans {S : Set Tₜ} {R : Tₜ → Set Tₜ} (hS : Coverₜ S) (hR : ∀ σ ∈ S, Coverₜ (R σ)) :
    ∃ S', Coverₜ S' ∧ ∀ ρ ∈ S', ∃ σ ∈ S, ∃ τ ∈ R σ, ρ ≤ σ ⊓ τ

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

end StructureTemplate.Sheaf
