import Mathlib.CategoryTheory.Monad.Types

/-!
# API template: monad, Kleisli category

A type former `Mₜ` with a unit `pureₜ : α → Mₜ α` and a bind `bindₜ : Mₜ α → (α → Mₜ β) → Mₜ β`
(distributions, measures, filters, sets of outcomes, …): the monad laws and what they give (the
Kleisli composition and its category, the structures `Monad`, `LawfulMonad` and
`CategoryTheory.Monad`), with three optional blocks: `map` and `join`, the operations of the other
presentation of a monad, related to `bind` by one equation each (the functor laws, the laws of
`join`), and commutativity (two independent computations can be swapped, as in Fubini's theorem).

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For probability mass
   functions: `local notation "Mₜ" => PMF`, `local notation "pureₜ" => PMF.pure`,
   `local notation "bindₜ" => PMF.bind`, `local notation "mapₜ" => PMF.map`. For measures:
   `Measure`, `Measure.dirac`, `Measure.bind`, `Measure.map`, `Measure.join`. Declare the variables
   before the notations that name them: a local notation can name a section variable declared above
   it, not one declared below it. The notations are used unapplied (`bindₜ m pureₜ`): point them at
   constants, not at notations that need their arguments.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The derived proofs pass arguments to the axioms by name
   (`bind_bind (m := m) (f := f) (g := g)`) and mostly rewrite with them, so an extra explicit
   hypothesis of the family's theorems (a measurability hypothesis) becomes a side goal of the
   rewrite instead of breaking the proof. Drop the blocks that do not apply.
4. **Rename** to the family's conventions (`dirac_bind` for `pure_bind` when the unit is `dirac`).
   The derived proofs use only the axioms, so they compile with few changes.
5. **Check** with `#lint`: the `simp` attributes here may not suit the family's simp set.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** The type former maps `Type` to `Type` here; use the family's universes
  (`Type u → Type u` for `PMF`, `Set`, `Filter`), or fix them in the notation
  (`local notation "Mₜ" => (PMF : Type → Type)`): otherwise the derived definitions (`toMonad`) get
  a universe of their own, which the axioms, stated in `Type`, do not have.
* **Hypotheses.** Add the hypotheses the family needs. Measures live on measurable spaces: add
  `[MeasurableSpace α]` to the `variable`s of the derived part, one per type. Their laws need
  measurability (`Measure.dirac_bind` needs `Measurable f`, `Measure.bind_bind` needs `f` and `g`
  almost everywhere measurable, `bind_pure_comp` needs `Measurable f`): add the hypotheses to the
  axioms, then to the derived statements that use them. The Kleisli morphisms are then the
  measurable maps `α → Measure β`, which Mathlib bundles as kernels (`ProbabilityTheory.Kernel`,
  composed by `∘ₖ`): use them as the morphisms of the Kleisli category.
* **Lean's monad classes.** `toMonad`, `toLawfulMonad` and `toCategoryMonad` need the type former
  on every type, as `Monad` does: drop them for a family that needs structure on the types (for
  measures, Mathlib's categorical monad is `MeasCat.Giry`, on measurable spaces). A family that
  already has a `Monad` instance (`PMF`) keeps its own and proves instead that its `bind` and
  `pure` are the family's (a `rfl` lemma `m >>= f = bindₜ m f`).
* **Other presentations.** A family whose primitive operations are `map` and `join` (Mathlib's
  `Measure.bind` is defined as `join (map f m)`) defines `bindₜ` that way, proves the monad laws
  from its own, and gets `bind_pure_comp` and `join_eq_bind` from them.
* **Names.** Follow the family and Mathlib: `LawfulMonad` calls `bind_bind` `bind_assoc`, and
  `PMF.map_comp` is `map_map` here.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.

## Families in Mathlib

`PMF` (`pure`, `bind`, `map`, commutative), `MeasureTheory.Measure` (`dirac`, `bind`, `map`,
`join`, with measurability hypotheses; commutative on s-finite measures), `Filter` (`pure`, `bind`,
`map`, `join`; not commutative), `Set` (`{a}`, `⋃ a ∈ s, f a`, `f '' s`, `⋃₀`; commutative).
-/

namespace StructureTemplate.Monad

open CategoryTheory

/-! ## Signature -/

/-- The type former: `Mₜ α` holds the computations with results in `α` (distributions, filters). -/
axiom TM : Type → Type
/-- The unit: `pureₜ a` returns `a` (a Dirac mass, a principal filter, a singleton). -/
axiom tpure {α : Type} : α → TM α
/-- Bind: `bindₜ m f` runs `m`, then `f` on its result (a mixture, a union). -/
axiom tbind {α β : Type} : TM α → (α → TM β) → TM β

local notation "Mₜ" => TM
local notation "pureₜ" => tpure
local notation "bindₜ" => tbind

/-! ## Axioms: monad -/

@[simp] axiom pure_bind {α β : Type} (a : α) (f : α → Mₜ β) : bindₜ (pureₜ a) f = f a

@[simp] axiom bind_pure {α : Type} (m : Mₜ α) : bindₜ m pureₜ = m

axiom bind_bind {α β γ : Type} (m : Mₜ α) (f : α → Mₜ β) (g : β → Mₜ γ) :
    bindₜ (bindₜ m f) g = bindₜ m (fun a => bindₜ (f a) g)

variable {α β γ δ : Type}

/-! ## Derived: monad -/

theorem bind_congr {m : Mₜ α} {f g : α → Mₜ β} (h : ∀ a, f a = g a) : bindₜ m f = bindₜ m g := by
  rw [funext h]

/-- Kleisli composition: `kcomp g f` is `f` followed by `g`, as `g ⊚ f` in the template
`Category`. -/
noncomputable def kcomp (g : β → Mₜ γ) (f : α → Mₜ β) : α → Mₜ γ :=
  fun a => bindₜ (f a) g

@[simp] theorem kcomp_apply (g : β → Mₜ γ) (f : α → Mₜ β) (a : α) :
    kcomp g f a = bindₜ (f a) g :=
  rfl

@[simp] theorem pure_kcomp (f : α → Mₜ β) : kcomp pureₜ f = f :=
  funext fun a => by rw [kcomp_apply, bind_pure]

@[simp] theorem kcomp_pure (g : α → Mₜ β) : kcomp g pureₜ = g :=
  funext fun a => by rw [kcomp_apply, pure_bind]

theorem kcomp_assoc (h : γ → Mₜ δ) (g : β → Mₜ γ) (f : α → Mₜ β) :
    kcomp (kcomp h g) f = kcomp h (kcomp g f) :=
  funext fun a => by rw [kcomp_apply, kcomp_apply, kcomp_apply, bind_bind (m := f a)]; rfl

theorem bind_kcomp (m : Mₜ α) (g : β → Mₜ γ) (f : α → Mₜ β) :
    bindₜ m (kcomp g f) = bindₜ (bindₜ m f) g := by
  rw [bind_bind (m := m) (f := f) (g := g)]
  rfl

/-- The Kleisli category: its morphisms from `α` to `β` are the maps `α → Mₜ β`, composed by
`kcomp` (`f ≫ g` is `kcomp g f`). A definition, not an instance: when the family is a `Monad`
whose `bind` and `pure` are the family's, Mathlib's `KleisliCat.category` is the same category. -/
@[instance_reducible] noncomputable def toKleisliCategory : Category (KleisliCat Mₜ) where
  Hom α β := α → Mₜ β
  id _ := pureₜ
  comp f g := kcomp g f
  id_comp f := kcomp_pure f
  comp_id f := pure_kcomp f
  assoc f g h := (kcomp_assoc h g f).symm

/-- Lean's `Monad` structure, with the `map` and `seq` that `bind` and `pure` give. A definition,
not an instance. -/
@[instance_reducible] noncomputable def toMonad : _root_.Monad Mₜ where
  pure := pureₜ
  bind := bindₜ

theorem toLawfulMonad : @LawfulMonad Mₜ toMonad :=
  letI := toMonad
  LawfulMonad.mk' _ (fun m => bind_pure m) (fun a f => pure_bind a f)
    (fun m f g => bind_bind m f g)

/-- The monad on the category of types, as a monad of category theory. -/
noncomputable def toCategoryMonad : CategoryTheory.Monad Type :=
  @ofTypeMonad Mₜ toMonad toLawfulMonad

/-! ## Signature: map -/

/-- The functor: `mapₜ f m` applies `f` to the results of `m` (a push-forward, an image). -/
axiom tmap {α β : Type} : (α → β) → Mₜ α → Mₜ β

local notation "mapₜ" => tmap

/-! ## Axioms: map -/

/-- `map` is `bind` followed by `pure`. -/
axiom bind_pure_comp {α β : Type} (f : α → β) (m : Mₜ α) :
    bindₜ m (fun a => pureₜ (f a)) = mapₜ f m

/-! ## Derived: map -/

theorem map_eq_bind (f : α → β) (m : Mₜ α) : mapₜ f m = bindₜ m (fun a => pureₜ (f a)) :=
  (bind_pure_comp f m).symm

@[simp] theorem map_pure (f : α → β) (a : α) : mapₜ f (pureₜ a) = pureₜ (f a) := by
  rw [← bind_pure_comp, pure_bind]

@[simp] theorem map_id (m : Mₜ α) : mapₜ id m = m := by
  rw [← bind_pure_comp]
  exact bind_pure m

theorem map_bind (g : β → γ) (m : Mₜ α) (f : α → Mₜ β) :
    mapₜ g (bindₜ m f) = bindₜ m (fun a => mapₜ g (f a)) := by
  rw [← bind_pure_comp (m := bindₜ m f), bind_bind (m := m) (f := f)]
  exact bind_congr fun a => bind_pure_comp g (f a)

theorem bind_map (f : α → β) (m : Mₜ α) (g : β → Mₜ γ) :
    bindₜ (mapₜ f m) g = bindₜ m (fun a => g (f a)) := by
  rw [← bind_pure_comp, bind_bind (m := m)]
  exact bind_congr fun a => pure_bind (f a) g

@[simp] theorem map_map (g : β → γ) (f : α → β) (m : Mₜ α) :
    mapₜ g (mapₜ f m) = mapₜ (g ∘ f) m := by
  rw [← bind_pure_comp (f := f), map_bind, ← bind_pure_comp]
  exact bind_congr fun a => map_pure g (f a)

theorem map_comp (g : β → γ) (f : α → β) (m : Mₜ α) : mapₜ (g ∘ f) m = mapₜ g (mapₜ f m) :=
  (map_map g f m).symm

/-- The `map` of `toMonad` is the family's. -/
theorem toMonad_map (f : α → β) (m : Mₜ α) :
    @Functor.map Mₜ toMonad.toApplicative.toFunctor α β f m = mapₜ f m :=
  bind_pure_comp f m

/-! ## Signature: join -/

/-- The multiplication: `joinₜ mm` flattens a computation of computations (a mixture). -/
axiom tjoin {α : Type} : Mₜ (Mₜ α) → Mₜ α

local notation "joinₜ" => tjoin

/-! ## Axioms: join -/

/-- `join` is `bind` with the identity. -/
axiom join_eq_bind {α : Type} (mm : Mₜ (Mₜ α)) : joinₜ mm = bindₜ mm id

/-! ## Derived: join -/

/-- `bind` is `map` followed by `join` (needs the block `map`). -/
theorem bind_eq_join_map (m : Mₜ α) (f : α → Mₜ β) : bindₜ m f = joinₜ (mapₜ f m) := by
  rw [join_eq_bind, bind_map]
  rfl

@[simp] theorem join_pure (m : Mₜ α) : joinₜ (pureₜ m) = m := by
  rw [join_eq_bind, pure_bind]
  rfl

@[simp] theorem join_map_pure (m : Mₜ α) : joinₜ (mapₜ pureₜ m) = m := by
  rw [← bind_eq_join_map, bind_pure]

theorem join_map_join (mmm : Mₜ (Mₜ (Mₜ α))) :
    joinₜ (mapₜ joinₜ mmm) = joinₜ (joinₜ mmm) := by
  rw [← bind_eq_join_map, join_eq_bind (mm := joinₜ mmm), join_eq_bind (mm := mmm),
    bind_bind (m := mmm)]
  exact bind_congr fun mm => join_eq_bind mm

theorem join_map_map (f : α → β) (mm : Mₜ (Mₜ α)) :
    joinₜ (mapₜ (mapₜ f) mm) = mapₜ f (joinₜ mm) := by
  rw [← bind_eq_join_map, join_eq_bind, map_bind]
  rfl

theorem join_bind (m : Mₜ α) (f : α → Mₜ (Mₜ β)) :
    joinₜ (bindₜ m f) = bindₜ m (fun a => joinₜ (f a)) := by
  rw [join_eq_bind, bind_bind (m := m) (f := f)]
  exact bind_congr fun a => (join_eq_bind (f a)).symm

/-! ## Axioms: commutative -/

/-- Two independent computations can be run in either order (Fubini). -/
axiom bind_comm {α β γ : Type} (m : Mₜ α) (n : Mₜ β) (f : α → β → Mₜ γ) :
    bindₜ m (fun a => bindₜ n (f a)) = bindₜ n (fun b => bindₜ m (fun a => f a b))

/-! ## Derived: commutative -/

/-- The product of two independent computations (the product measure). -/
noncomputable def prod (m : Mₜ α) (n : Mₜ β) : Mₜ (α × β) :=
  bindₜ m fun a => bindₜ n fun b => pureₜ (a, b)

theorem bind_prod (m : Mₜ α) (n : Mₜ β) (f : α × β → Mₜ γ) :
    bindₜ (prod m n) f = bindₜ m (fun a => bindₜ n (fun b => f (a, b))) := by
  rw [prod, bind_bind (m := m)]
  refine bind_congr fun a => ?_
  rw [bind_bind (m := n)]
  exact bind_congr fun b => pure_bind (a, b) f

theorem bind_prod' (m : Mₜ α) (n : Mₜ β) (f : α × β → Mₜ γ) :
    bindₜ (prod m n) f = bindₜ n (fun b => bindₜ m (fun a => f (a, b))) := by
  rw [bind_prod, bind_comm]

theorem prod_swap (m : Mₜ α) (n : Mₜ β) : bindₜ (prod m n) (fun p => pureₜ p.swap) = prod n m := by
  rw [bind_prod']
  rfl

@[simp] theorem prod_pure_left (a : α) (n : Mₜ β) :
    prod (pureₜ a) n = bindₜ n (fun b => pureₜ (a, b)) := by
  rw [prod, pure_bind]

@[simp] theorem prod_pure_right (m : Mₜ α) (b : β) :
    prod m (pureₜ b) = bindₜ m (fun a => pureₜ (a, b)) := by
  rw [prod]
  exact bind_congr fun a => pure_bind b _

end StructureTemplate.Monad
