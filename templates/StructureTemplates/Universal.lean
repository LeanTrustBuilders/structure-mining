import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# API template: universal property (free objects, quotients, localizations)

An object `Freeₜ X` built from `X` (a free group on a type, a tensor algebra on a module) with a
unit `ofₜ X : X → Freeₜ X` and a `liftₜ` that extends every morphism `f : X → M` to a morphism
`Freeₜ X ⟶ M`, uniquely: the universal property and what it gives (`lift` as an equivalence, its
naturality, the functor `map` and its laws, uniqueness up to isomorphism, the adjunction), with one
optional block: quotients and localizations (a morphism `mkₜ : X ⟶ Q` through which the morphisms
out of `X` that satisfy a condition factor uniquely: respecting a relation, vanishing on a normal
subgroup, inverting the elements of a submonoid).

The unit and the morphisms it extends live in a second category, the category of generators
(types and functions for free groups, modules and linear maps for tensor algebras, groups for the
abelianization), reached from the first by a forgetful functor: `↥ₜ M` is the underlying object of
`M` and `⇑ₜ g` the underlying morphism of `g`.

## Instantiating it

1. Copy the file next to the family, and replace the namespace by the family's.
2. **Signature.** Replace each `axiom` of a signature block by the family's context (`variable`s),
   and point the local notations at the family's types and operations. For free groups, with
   bundled groups and types as generators: `local notation "Homₜ" => MonoidHom`,
   `local infixr:80 " ⊚ " => MonoidHom.comp`, `local notation "Hom'ₜ" => Fun`,
   `local infixr:80 " ⊙ " => Function.comp`, `local notation "⇑ₜ" => DFunLike.coe`,
   `local notation "Freeₜ " X:max => GrpCat.of (FreeGroup X)`, and `ofₜ`, `liftₜ` at
   `FreeGroup.of`, `FreeGroup.lift` (see `Examples/FreeGroupUniversal.lean`). Declare the variables
   before the notations that name them: a local notation can name a section variable declared above
   it, not one declared below it. The derived part always applies the notations, so they may take
   one argument (`"Freeₜ " X:max`, with the space); point those with two at a constant, defined if
   need be (`Fun X Y := X → Y` in the example): the pretty-printer drops the space between two
   arguments of a notation, which Mathlib's whitespace linter flags.
3. **Axioms.** Replace each `axiom` of an axiom block by a theorem of the family with the same name
   and binders, proved for its operations. The category axioms of each side come from its category
   API (template `Category`), the forgetful functor's from the coercion lemmas
   (`MonoidHom.coe_comp`).
   The derived proofs pass arguments to the axioms by name (`lift_comp_of (f := f)`), so an extra
   explicit argument of the family's theorems (a ring `R`) does not break them. Drop the blocks that
   do not apply.
4. **Rename** to the family's conventions. The derived proofs use only the axioms, so they compile
   with few changes.
5. **Check** with `#lint`: the `simp` attributes here may not suit the family's simp set.

## Adapting it

The file is a starting point, not a specification to conform to: its purpose is to help write the
family's API. Modify it freely.

* **Universes.** Objects and morphisms live in `Type` here; use the family's universes (`Type u`,
  `Sort u`, several of them), or fix them in the notations (`(GrpCat : Type 1)`).
* **Hypotheses.** Add the hypotheses the family needs, to the signature (instances on each object,
  a ring `R` and a module `M`) or to single statements.
* **Objects.** The objects can be bundled (`GrpCat`, `ModuleCat R`) or not: only `toCategory`,
  `toCategory'`, `toForget`, `toFree`, `toAdjunction` and `uniqueUpToIso` need a type of objects,
  and they name their instances explicitly, so a Mathlib category on the same objects does not
  interfere. With bundled objects, the types of `ofₜ X`, `liftₜ f` and `mkₜ` must name the bundled
  objects (`X → GrpCat.of (FreeGroup X)`, not `X → FreeGroup X`): Lean cannot recover a bundled
  object from its carrier, and the derived proofs unify through these types. Wrap the family's
  operations in abbreviations with those types if need be. When the generators are types and
  functions (`Hom'ₜ X Y := X → Y`), the category of generators' axioms hold by `rfl`, and the
  pointwise forms (`lift f (of a) = f a`, Mathlib's `lift_apply_of`, `aeval_X`) are `congrFun` of
  the axioms.
* **Equivalence.** Mathlib often gives `lift` as an equivalence (`FreeGroup.lift : (α → G) ≃ _`):
  `liftₜ f` is then the equivalence applied, and `liftEquiv` is that equivalence.
* **Quotients and localizations.** When there is a single object to quotient (a group `G` and a
  normal subgroup `N`, a ring and a submonoid), the block `quotient` applies: `Respₜ f` is the
  condition (`N ≤ f.ker`, `∀ y : S, IsUnit (f y)`, `∀ a b, r a b → f a = f b`). The derived part
  names `resp_mk` unapplied: make the quotient's parameters implicit (`{N : Subgroup G}`).
  `Quotient.lift` on types is the case where the category is types and the condition is respecting
  the setoid.
* **What the family already has.** A family with its own `map` (`FreeGroup.map`) proves that it is
  this `map` (`FreeGroup.map_eq_lift`) and keeps its own; an existing adjunction
  (`MvPolynomial`'s, `Abelianization`'s) gives the API through Mathlib's `Adjunction` lemmas.
* **Names.** Follow the family and Mathlib: `lift_comp_of` is `FreeMonoid.lift_comp_of`,
  `TensorAlgebra.ι_comp_lift`, pointwise `FreeGroup.lift_apply_of`, `MvPolynomial.aeval_X`;
  `hom_ext` is `FreeGroup.ext_hom`, `MvPolynomial.algHom_ext`; `comp_lift` is
  `MvPolynomial.comp_aeval`; `lift_restrict` is `FreeMonoid.lift_restrict`,
  `TensorAlgebra.lift_comp_ι`.
* **Module system.** Under Lean's module system the family's definitions may not be exposed, and
  `rfl` proofs that see through them fail in another module: go through the family's simp lemmas.
* **Entries.** Drop what does not apply or is not worth having, weaken or strengthen statements,
  change their form (an `iff` instead of two implications, a `simp` orientation), and rewrite proofs
  that do not fit.
* **Additions.** Add what the family needs beyond the template; if it is general, it may belong
  in the template too.

## Families in Mathlib

Free objects: `FreeGroup.lift`, `FreeMonoid.lift`, `FreeAbelianGroup.lift`, `FreeAlgebra.lift`,
`MvPolynomial.aeval`, `TensorAlgebra.lift` (generators: modules), `Abelianization.lift`
(generators: groups). Quotients and localizations: `Quotient.lift`, `QuotientGroup.lift`,
`Ideal.Quotient.lift`, `RingQuot.lift`, `IsLocalization.lift`.
-/

namespace StructureTemplate.Universal

open CategoryTheory

/-! ## Signature -/

/-- The objects where the universal objects live (groups, algebras). -/
axiom TObj : Type
/-- Their morphisms from `M` to `N`. -/
axiom THom : TObj → TObj → Type
/-- Composition: `g ⊚ f` is `f` followed by `g`. -/
axiom tcomp {X Y Z : TObj} : THom Y Z → THom X Y → THom X Z
/-- The identity of `M`. -/
axiom tid (M : TObj) : THom M M
/-- The generators (types, modules). -/
axiom TObj' : Type
/-- Their morphisms from `X` to `Y` (functions, linear maps). -/
axiom THom' : TObj' → TObj' → Type
/-- Composition of generators' morphisms: `g ⊙ f` is `f` followed by `g`. -/
axiom tcomp' {X Y Z : TObj'} : THom' Y Z → THom' X Y → THom' X Z
/-- The identity of `X`. -/
axiom tid' (X : TObj') : THom' X X
/-- The underlying generator of an object (its type, its module). -/
axiom TU : TObj → TObj'
/-- The underlying morphism of a morphism (its function, its linear map). -/
axiom tforget {M N : TObj} : THom M N → THom' (TU M) (TU N)
/-- The universal object on `X` (the free group, the tensor algebra). -/
axiom TFree : TObj' → TObj
/-- The unit: `X` in its universal object (`FreeGroup.of`, `TensorAlgebra.ι`). -/
axiom tof (X : TObj') : THom' X (TU (TFree X))
/-- The extension of `f : X → M` to the universal object. -/
axiom tlift {X : TObj'} {M : TObj} : THom' X (TU M) → THom (TFree X) M

local notation "Objₜ" => TObj
local notation "Homₜ" => THom
local infixr:80 " ⊚ " => tcomp
local notation "𝟙ₜ" => tid
local notation "Obj'ₜ" => TObj'
local notation "Hom'ₜ" => THom'
local infixr:80 " ⊙ " => tcomp'
local notation "𝟙'ₜ" => tid'
local notation "↥ₜ" => TU
local notation "⇑ₜ" => tforget
local notation "Freeₜ" => TFree
local notation "ofₜ" => tof
local notation "liftₜ" => tlift

/-! ## Axioms: category -/

axiom comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f

@[simp] axiom id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f

@[simp] axiom comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f

/-! ## Axioms: category of generators -/

axiom comp_assoc' {W X Y Z : Obj'ₜ} (h : Hom'ₜ Y Z) (g : Hom'ₜ X Y) (f : Hom'ₜ W X) :
    (h ⊙ g) ⊙ f = h ⊙ g ⊙ f

@[simp] axiom id_comp' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : 𝟙'ₜ Y ⊙ f = f

@[simp] axiom comp_id' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : f ⊙ 𝟙'ₜ X = f

/-! ## Axioms: forgetful functor -/

@[simp] axiom coe_comp {L M N : Objₜ} (g : Homₜ M N) (f : Homₜ L M) : ⇑ₜ (g ⊚ f) = ⇑ₜ g ⊙ ⇑ₜ f

@[simp] axiom coe_id (M : Objₜ) : ⇑ₜ (𝟙ₜ M) = 𝟙'ₜ (↥ₜ M)

/-! ## Axioms: universal property -/

/-- The extension of `f` restricts to `f` on the generators. -/
@[simp] axiom lift_comp_of {X : Obj'ₜ} {M : Objₜ} (f : Hom'ₜ X (↥ₜ M)) :
    ⇑ₜ (liftₜ f) ⊙ ofₜ X = f

/-- Two morphisms out of a universal object that agree on the generators are equal. -/
axiom hom_ext {X : Obj'ₜ} {M : Objₜ} {g h : Homₜ (Freeₜ X) M} (w : ⇑ₜ g ⊙ ofₜ X = ⇑ₜ h ⊙ ofₜ X) :
    g = h

variable {L M N : Objₜ} {X Y Z : Obj'ₜ}

/-! ## Derived: category -/

/-- The category of the universal objects' side (`f ≫ g` is `g ⊚ f`). A definition, not an
instance: the objects may carry other categories. -/
@[instance_reducible] noncomputable def toCategory : Category Objₜ where
  Hom M N := Homₜ M N
  id M := 𝟙ₜ M
  comp f g := g ⊚ f
  id_comp f := comp_id (f := f)
  comp_id f := id_comp (f := f)
  assoc f g h := (comp_assoc (h := h) (g := g) (f := f)).symm

/-! ## Derived: category of generators -/

/-- The category of generators, like `toCategory`. -/
@[instance_reducible] noncomputable def toCategory' : Category Obj'ₜ where
  Hom X Y := Hom'ₜ X Y
  id X := 𝟙'ₜ X
  comp f g := g ⊙ f
  id_comp f := comp_id' (f := f)
  comp_id f := id_comp' (f := f)
  assoc f g h := (comp_assoc' (h := h) (g := g) (f := f)).symm

/-! ## Derived: forgetful functor -/

theorem coe_comp_assoc (g : Homₜ M N) (f : Homₜ L M) (k : Hom'ₜ X (↥ₜ L)) :
    ⇑ₜ (g ⊚ f) ⊙ k = ⇑ₜ g ⊙ ⇑ₜ f ⊙ k := by
  rw [coe_comp, comp_assoc']

/-- The forgetful functor. Built with its instances named, as are `toFree` and `toAdjunction`. -/
noncomputable def toForget : @CategoryTheory.Functor Objₜ toCategory Obj'ₜ toCategory' :=
  @CategoryTheory.Functor.mk Objₜ toCategory Obj'ₜ toCategory' (fun M => ↥ₜ M)
    (fun {_ _} (f : Homₜ _ _) => ⇑ₜ f) (fun M => coe_id M) fun f g => coe_comp (g := g) (f := f)

/-! ## Derived: universal property -/

/-- A morphism that restricts to `f` on the generators is the extension of `f`. -/
theorem lift_unique {f : Hom'ₜ X (↥ₜ M)} {g : Homₜ (Freeₜ X) M} (h : ⇑ₜ g ⊙ ofₜ X = f) :
    g = liftₜ f :=
  hom_ext (by rw [h, lift_comp_of])

/-- A morphism out of a universal object is the extension of its restriction. -/
@[simp] theorem lift_restrict (g : Homₜ (Freeₜ X) M) : liftₜ (⇑ₜ g ⊙ ofₜ X) = g :=
  (lift_unique rfl).symm

theorem lift_injective : Function.Injective (fun f : Hom'ₜ X (↥ₜ M) => liftₜ f) := fun f f' h => by
  rw [← lift_comp_of (f := f), ← lift_comp_of (f := f')]
  exact congrArg (fun g => ⇑ₜ g ⊙ ofₜ X) h

@[simp] theorem lift_inj {f f' : Hom'ₜ X (↥ₜ M)} : liftₜ f = liftₜ f' ↔ f = f' :=
  lift_injective.eq_iff

/-- The extension of the unit is the identity. -/
@[simp] theorem lift_of_eq_id (X : Obj'ₜ) : liftₜ (ofₜ X) = 𝟙ₜ (Freeₜ X) :=
  (lift_unique (by rw [coe_id, id_comp'])).symm

theorem comp_lift (g : Homₜ M N) (f : Hom'ₜ X (↥ₜ M)) : g ⊚ liftₜ f = liftₜ (⇑ₜ g ⊙ f) :=
  lift_unique (by rw [coe_comp_assoc, lift_comp_of])

/-- `liftₜ` as an equivalence between the morphisms on the generators and the morphisms out of the
universal object. -/
noncomputable def liftEquiv : Hom'ₜ X (↥ₜ M) ≃ Homₜ (Freeₜ X) M where
  toFun f := liftₜ f
  invFun g := ⇑ₜ g ⊙ ofₜ X
  left_inv f := lift_comp_of f
  right_inv g := lift_restrict g

@[simp] theorem liftEquiv_apply (f : Hom'ₜ X (↥ₜ M)) : liftEquiv f = liftₜ f :=
  rfl

@[simp] theorem liftEquiv_symm_apply (g : Homₜ (Freeₜ X) M) :
    liftEquiv.symm g = ⇑ₜ g ⊙ ofₜ X :=
  rfl

/-- The universal construction on morphisms (`FreeGroup.map`). -/
noncomputable def map (f : Hom'ₜ X Y) : Homₜ (Freeₜ X) (Freeₜ Y) :=
  liftₜ (ofₜ Y ⊙ f)

/-- `map` is natural: it sends generators to generators. -/
@[simp] theorem map_comp_of (f : Hom'ₜ X Y) : ⇑ₜ (map f) ⊙ ofₜ X = ofₜ Y ⊙ f :=
  lift_comp_of _

@[simp] theorem map_id (X : Obj'ₜ) : map (𝟙'ₜ X) = 𝟙ₜ (Freeₜ X) := by
  rw [map, comp_id', lift_of_eq_id]

theorem lift_comp_map (g : Hom'ₜ Y (↥ₜ M)) (f : Hom'ₜ X Y) : liftₜ g ⊚ map f = liftₜ (g ⊙ f) :=
  lift_unique (by rw [coe_comp_assoc, map_comp_of, ← comp_assoc', lift_comp_of])

theorem map_comp (g : Hom'ₜ Y Z) (f : Hom'ₜ X Y) : map (g ⊙ f) = map g ⊚ map f :=
  calc map (g ⊙ f) = liftₜ ((ofₜ Z ⊙ g) ⊙ f) := by rw [comp_assoc']; rfl
    _ = map g ⊚ map f := (lift_comp_map (g := ofₜ Z ⊙ g) (f := f)).symm

/-- The universal construction as a functor. -/
noncomputable def toFree : @CategoryTheory.Functor Obj'ₜ toCategory' Objₜ toCategory :=
  @CategoryTheory.Functor.mk Obj'ₜ toCategory' Objₜ toCategory (fun X => Freeₜ X)
    (fun {_ _} (f : Hom'ₜ _ _) => map f) (fun X => map_id X) fun f g => map_comp (g := g) (f := f)

/-- The universal construction is left adjoint to the forgetful functor. -/
noncomputable def toAdjunction :
    @Adjunction Obj'ₜ toCategory' Objₜ toCategory toFree toForget :=
  @Adjunction.mkOfHomEquiv Obj'ₜ toCategory' Objₜ toCategory toFree toForget <|
    @Adjunction.CoreHomEquiv.mk Obj'ₜ toCategory' Objₜ toCategory toFree toForget
      (fun _ _ => liftEquiv.symm) (fun f g => (lift_comp_map (g := g) (f := f)).symm)
      fun f g => coe_comp_assoc (g := g) (f := f) (k := ofₜ _)

/-- Another object with the universal property on `X` is isomorphic to `Freeₜ X`: given
`i : X → ↥ₜ A`, a morphism `l : A ⟶ Freeₜ X` with `l ∘ i = ofₜ X`, and uniqueness of the morphisms
out of `A`, the extension of `i` and `l` are inverse. -/
theorem comp_lift_eq_id {A : Objₜ} {i : Hom'ₜ X (↥ₜ A)} {l : Homₜ A (Freeₜ X)}
    (hl : ⇑ₜ l ⊙ i = ofₜ X) : l ⊚ liftₜ i = 𝟙ₜ (Freeₜ X) := by
  rw [comp_lift, hl, lift_of_eq_id]

theorem lift_comp_eq_id {A : Objₜ} {i : Hom'ₜ X (↥ₜ A)} {l : Homₜ A (Freeₜ X)}
    (hl : ⇑ₜ l ⊙ i = ofₜ X) (hA : ∀ g h : Homₜ A A, ⇑ₜ g ⊙ i = ⇑ₜ h ⊙ i → g = h) :
    liftₜ i ⊚ l = 𝟙ₜ A :=
  hA _ _ (by rw [coe_comp_assoc, hl, lift_comp_of, coe_id, id_comp'])

/-- The isomorphism between two objects with the universal property on `X`. -/
noncomputable def uniqueUpToIso {A : Objₜ} {i : Hom'ₜ X (↥ₜ A)} {l : Homₜ A (Freeₜ X)}
    (hl : ⇑ₜ l ⊙ i = ofₜ X) (hA : ∀ g h : Homₜ A A, ⇑ₜ g ⊙ i = ⇑ₜ h ⊙ i → g = h) :
    @Iso Objₜ toCategory (Freeₜ X) A :=
  @Iso.mk Objₜ toCategory (Freeₜ X) A (liftₜ i) l (comp_lift_eq_id hl) (lift_comp_eq_id hl hA)

/-! ## Signature: quotient -/

/-- The object to quotient (a group, a ring). -/
axiom TX : Objₜ
/-- The quotient (`G ⧸ N`, a localization). -/
axiom TQ : Objₜ
/-- The condition on the morphisms out of `TX` that the quotient map satisfies and that the
morphisms out of the quotient come from: respecting a relation, vanishing on a normal subgroup,
inverting the elements of a submonoid. -/
axiom TResp {M : Objₜ} : Homₜ TX M → Prop
/-- The quotient map (`QuotientGroup.mk'`, `algebraMap R S`). -/
axiom tmk : Homₜ TX TQ
/-- The morphism out of the quotient that a morphism satisfying the condition factors through. -/
axiom tqlift {M : Objₜ} (f : Homₜ TX M) (hf : TResp f) : Homₜ TQ M

local notation "Xₜ" => TX
local notation "Qₜ" => TQ
local notation "Respₜ" => TResp
local notation "mkₜ" => tmk
local notation "qliftₜ" => tqlift

/-! ## Axioms: quotient -/

/-- The quotient map satisfies the condition. -/
axiom resp_mk : Respₜ mkₜ

/-- The condition is stable under composition on the left. -/
axiom resp_comp {M N : Objₜ} (g : Homₜ M N) {f : Homₜ Xₜ M} : Respₜ f → Respₜ (g ⊚ f)

@[simp] axiom qlift_comp_mk {M : Objₜ} (f : Homₜ Xₜ M) (hf : Respₜ f) : qliftₜ f hf ⊚ mkₜ = f

/-- Two morphisms out of the quotient that agree after the quotient map are equal. -/
axiom hom_ext_mk {M : Objₜ} {g h : Homₜ Qₜ M} (w : g ⊚ mkₜ = h ⊚ mkₜ) : g = h

/-! ## Derived: quotient -/

theorem qlift_unique {f : Homₜ Xₜ M} {hf : Respₜ f} {g : Homₜ Qₜ M} (h : g ⊚ mkₜ = f) :
    g = qliftₜ f hf :=
  hom_ext_mk (by rw [h, qlift_comp_mk])

@[simp] theorem qlift_restrict (g : Homₜ Qₜ M) (hg : Respₜ (g ⊚ mkₜ)) :
    qliftₜ (g ⊚ mkₜ) hg = g :=
  (qlift_unique rfl).symm

@[simp] theorem qlift_mk_eq_id : qliftₜ mkₜ resp_mk = 𝟙ₜ Qₜ :=
  (qlift_unique (id_comp (f := mkₜ))).symm

theorem comp_qlift (g : Homₜ M N) (f : Homₜ Xₜ M) (hf : Respₜ f) :
    g ⊚ qliftₜ f hf = qliftₜ (g ⊚ f) (resp_comp g hf) :=
  qlift_unique (by rw [comp_assoc, qlift_comp_mk])

@[simp] theorem qlift_inj {f f' : Homₜ Xₜ M} {hf : Respₜ f} {hf' : Respₜ f'} :
    qliftₜ f hf = qliftₜ f' hf' ↔ f = f' := by
  constructor
  · intro h
    rw [← qlift_comp_mk (f := f) (hf := hf), h, qlift_comp_mk]
  · rintro rfl
    rfl

/-- Every morphism out of the quotient, restricted, satisfies the condition. -/
theorem resp_comp_mk (g : Homₜ Qₜ M) : Respₜ (g ⊚ mkₜ) :=
  resp_comp g resp_mk

/-- A morphism satisfies the condition exactly when it factors through the quotient. -/
theorem resp_iff_exists (f : Homₜ Xₜ M) : Respₜ f ↔ ∃ g : Homₜ Qₜ M, g ⊚ mkₜ = f :=
  ⟨fun hf => ⟨qliftₜ f hf, qlift_comp_mk f hf⟩, fun ⟨g, hg⟩ => hg ▸ resp_comp_mk g⟩

/-- `qliftₜ` as an equivalence between the morphisms satisfying the condition and the morphisms
out of the quotient. -/
noncomputable def qliftEquiv : {f : Homₜ Xₜ M // Respₜ f} ≃ Homₜ Qₜ M where
  toFun f := qliftₜ f.val f.property
  invFun g := ⟨g ⊚ mkₜ, resp_comp_mk g⟩
  left_inv f := Subtype.ext (qlift_comp_mk f.val f.property)
  right_inv g := qlift_restrict g _

end StructureTemplate.Universal
