import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Example: the monad template instantiated for `PMF`

Generated from `StructureTemplates/Monad.lean`: the signature points at `PMF.pure`, `PMF.bind` and
`PMF.map` (with `PMF` in `Type`, the template's universe), the axioms are Mathlib's lemmas, and
every other line is the template's, unchanged. Mathlib has no `PMF.join`: the instantiation defines
it (`join`), and the block `join` then gives its API.
-/

namespace StructureTemplate.Examples.PMFMonad

open CategoryTheory

/-! ## Signature -/

local notation "Mₜ" => (PMF : Type → Type)
local notation "pureₜ" => PMF.pure
local notation "bindₜ" => PMF.bind

/-! ## Axioms: monad -/

@[simp] theorem pure_bind {α β : Type} (a : α) (f : α → Mₜ β) : bindₜ (pureₜ a) f = f a :=
  PMF.pure_bind a f

@[simp] theorem bind_pure {α : Type} (m : Mₜ α) : bindₜ m pureₜ = m :=
  PMF.bind_pure m

theorem bind_bind {α β γ : Type} (m : Mₜ α) (f : α → Mₜ β) (g : β → Mₜ γ) :
    bindₜ (bindₜ m f) g = bindₜ m (fun a => bindₜ (f a) g) :=
  PMF.bind_bind m f g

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

local notation "mapₜ" => PMF.map

/-! ## Axioms: map -/

/-- `map` is `bind` followed by `pure`. -/
theorem bind_pure_comp {α β : Type} (f : α → β) (m : Mₜ α) :
    bindₜ m (fun a => pureₜ (f a)) = mapₜ f m :=
  PMF.bind_pure_comp f m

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

/-- The multiplication: `join pp` is the mixture of the distributions that `pp` draws. -/
noncomputable def join {α : Type} (pp : PMF (PMF α)) : PMF α :=
  pp.bind id

local notation "joinₜ" => join

/-! ## Axioms: join -/

/-- `join` is `bind` with the identity. -/
theorem join_eq_bind {α : Type} (mm : Mₜ (Mₜ α)) : joinₜ mm = bindₜ mm id :=
  rfl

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
theorem bind_comm {α β γ : Type} (m : Mₜ α) (n : Mₜ β) (f : α → β → Mₜ γ) :
    bindₜ m (fun a => bindₜ n (f a)) = bindₜ n (fun b => bindₜ m (fun a => f a b)) :=
  PMF.bind_comm m n f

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

end StructureTemplate.Examples.PMFMonad
