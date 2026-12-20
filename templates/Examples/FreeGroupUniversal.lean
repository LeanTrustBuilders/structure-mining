import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Example: the universal-property template instantiated for free groups and quotient groups

Generated from `StructureTemplates/Universal.lean`: the universal objects are groups (`GrpCat` in
`Type`, with monoid homomorphisms), the generators are types and functions, the forgetful functor
is the coercion to functions, and the universal object on a type is its free group; the block
`quotient` is the quotient of a group `G` by a normal subgroup `K`, with the condition
`K ≤ f.ker`. The axioms are Mathlib's lemmas (those of the functions hold by `rfl`), and every
other line is the template's, unchanged. The signature adds four abbreviations (`of`, `lift`, `mk`,
`qlift`): Mathlib's operations with types that name the bundled groups
(`X → GrpCat.of (FreeGroup X)` for `FreeGroup.of`), since Lean cannot recover a bundled group from
its carrier; and `Fun X Y` for `X → Y`, so that `Hom'ₜ` points at a constant.
-/

namespace StructureTemplate.Examples.FreeGroupUniversal

open CategoryTheory

/-! ## Signature -/

local notation "Objₜ" => (GrpCat : Type 1)
local notation "Homₜ" => MonoidHom
local infixr:80 " ⊚ " => MonoidHom.comp
local notation "𝟙ₜ" => MonoidHom.id
local notation "Obj'ₜ" => Type

/-- The functions from `X` to `Y`: a constant for the notation `Hom'ₜ` to point at. -/
abbrev Fun (X Y : Type) : Type :=
  X → Y

local notation "Hom'ₜ" => Fun
local infixr:80 " ⊙ " => Function.comp
local notation "𝟙'ₜ " X:max => @id X
local notation "↥ₜ" => GrpCat.carrier
local notation "⇑ₜ" => DFunLike.coe
local notation "Freeₜ " X:max => GrpCat.of (FreeGroup X)

/-- `FreeGroup.of`, into the bundled free group. -/
abbrev of (X : Type) : X → GrpCat.of (FreeGroup X) :=
  FreeGroup.of

/-- `FreeGroup.lift`, out of the bundled free group. -/
abbrev lift {X : Type} {M : GrpCat} (f : X → M) : GrpCat.of (FreeGroup X) →* M :=
  FreeGroup.lift f

local notation "ofₜ" => of
local notation "liftₜ" => lift

/-! ## Axioms: category -/

theorem comp_assoc {W X Y Z : Objₜ} (h : Homₜ Y Z) (g : Homₜ X Y) (f : Homₜ W X) :
    (h ⊚ g) ⊚ f = h ⊚ g ⊚ f :=
  MonoidHom.comp_assoc f g h

@[simp] theorem id_comp {X Y : Objₜ} (f : Homₜ X Y) : 𝟙ₜ Y ⊚ f = f :=
  MonoidHom.id_comp f

@[simp] theorem comp_id {X Y : Objₜ} (f : Homₜ X Y) : f ⊚ 𝟙ₜ X = f :=
  MonoidHom.comp_id f

/-! ## Axioms: category of generators -/

theorem comp_assoc' {W X Y Z : Obj'ₜ} (h : Hom'ₜ Y Z) (g : Hom'ₜ X Y) (f : Hom'ₜ W X) :
    (h ⊙ g) ⊙ f = h ⊙ g ⊙ f :=
  rfl

@[simp] theorem id_comp' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : 𝟙'ₜ Y ⊙ f = f :=
  rfl

@[simp] theorem comp_id' {X Y : Obj'ₜ} (f : Hom'ₜ X Y) : f ⊙ 𝟙'ₜ X = f :=
  rfl

/-! ## Axioms: forgetful functor -/

@[simp] theorem coe_comp {L M N : Objₜ} (g : Homₜ M N) (f : Homₜ L M) : ⇑ₜ (g ⊚ f) = ⇑ₜ g ⊙ ⇑ₜ f :=
  MonoidHom.coe_comp g f

@[simp] theorem coe_id (M : Objₜ) : ⇑ₜ (𝟙ₜ M) = 𝟙'ₜ (↥ₜ M) :=
  MonoidHom.coe_id

/-! ## Axioms: universal property -/

/-- The extension of `f` restricts to `f` on the generators. -/
@[simp] theorem lift_comp_of {X : Obj'ₜ} {M : Objₜ} (f : Hom'ₜ X (↥ₜ M)) :
    ⇑ₜ (liftₜ f) ⊙ ofₜ X = f :=
  funext fun _ => FreeGroup.lift_apply_of

/-- Two morphisms out of a universal object that agree on the generators are equal. -/
theorem hom_ext {X : Obj'ₜ} {M : Objₜ} {g h : Homₜ (Freeₜ X) M} (w : ⇑ₜ g ⊙ ofₜ X = ⇑ₜ h ⊙ ofₜ X) :
    g = h :=
  FreeGroup.ext_hom g h fun a => congrFun w a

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

variable {G : Type} [Group G] {K : Subgroup G} [K.Normal]

/-- `QuotientGroup.mk'`, between the bundled groups. -/
abbrev mk : GrpCat.of G →* GrpCat.of (G ⧸ K) :=
  QuotientGroup.mk' K

/-- `QuotientGroup.lift`, out of the bundled quotient. -/
abbrev qlift {M : GrpCat} (f : GrpCat.of G →* M) (hf : K ≤ f.ker) : GrpCat.of (G ⧸ K) →* M :=
  QuotientGroup.lift K f hf

local notation "Xₜ" => GrpCat.of G
local notation "Qₜ" => GrpCat.of (G ⧸ K)
local notation "Respₜ " f:max => K ≤ MonoidHom.ker f
local notation "mkₜ" => mk (K := K)
local notation "qliftₜ" => qlift (K := K)

/-! ## Axioms: quotient -/

/-- The quotient map satisfies the condition. -/
theorem resp_mk : Respₜ mkₜ :=
  (QuotientGroup.ker_mk' K).ge

omit [K.Normal] in
/-- The condition is stable under composition on the left. -/
theorem resp_comp {M N : Objₜ} (g : Homₜ M N) {f : Homₜ Xₜ M} : Respₜ f → Respₜ (g ⊚ f) :=
  fun hf x hx => MonoidHom.mem_ker.mpr (by
    rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hf hx), map_one])

@[simp] theorem qlift_comp_mk {M : Objₜ} (f : Homₜ Xₜ M) (hf : Respₜ f) : qliftₜ f hf ⊚ mkₜ = f :=
  QuotientGroup.lift_comp_mk' K f hf

/-- Two morphisms out of the quotient that agree after the quotient map are equal. -/
theorem hom_ext_mk {M : Objₜ} {g h : Homₜ Qₜ M} (w : g ⊚ mkₜ = h ⊚ mkₜ) : g = h :=
  QuotientGroup.monoidHom_ext K w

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

end StructureTemplate.Examples.FreeGroupUniversal
