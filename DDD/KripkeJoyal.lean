import DDD.Behaviour
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Subpresheaf.Image
import Mathlib.CategoryTheory.Subpresheaf.Subobject
import Mathlib.CategoryTheory.Yoneda

/-!
# Kripke–Joyal semantics of the formulas of `Behaviour.lean`

`Formula.holds` is defined by clauses on states. This module interprets each
formula in the topos of presheaves on the stages of the state space, by the
operations of that topos on subobjects, and proves that the interpretation holds
at a state exactly when `holds` does.

- `Truth α`: the subobjects of the terminal presheaf on a preorder `α`, Mathlib's
  `Subpresheaf`, which `Subpresheaf.orderIsoSubobject` identifies with the
  subobjects of the topos. A truth value holds at `a` when the terminal presheaf
  has its element there; it then holds at every `b ≤ a`.
- On truth values: the meets and joins of `Subpresheaf`; the Heyting implication
  `himp`, the largest `C` with `C ⊓ A ≤ B` (`le_himp_iff`); `interior P`, the
  largest truth value inside a condition.
- `StateSpace.Stage`: the states of a state space, with `x ≤ y` when `x` is
  reachable from `y`. An arrow of the category of stages goes from a state to an
  earlier one, so a presheaf on the stages is a copresheaf on the state space,
  whose elements carry forward along reachability.
- Along a monotone map `f` of preorders, `Truth.comap f` precomposes with the
  functor that `f` induces. Along a map of state spaces it is `Truth.pull f`,
  and `Truth.ex f` and `Truth.all f` are its left and right adjoints
  (`ex_le_iff`, `le_all_iff`).
- A domain of quantification `D` over a preorder is a subpresheaf of a constant
  presheaf, `Domain.presheaf`, with its arrow `Domain.toOne` to the terminal
  presheaf; a type of entities gives one (`Entities.domain`). A family of truth
  values indexed by the elements is a subpresheaf of it (`Truth.family`).
  Weakening is the preimage along `toOne`; the existential quantifier is the
  image along `toOne`, left adjoint to weakening by Mathlib's
  `Subpresheaf.image_le_iff` (`any_le_iff`); the universal quantifier is its
  right adjoint (`le_every_iff`).

`Formula.interp` sends each connective and quantifier to that operation.
`Formula.holds_interp`: the interpretation of `φ` holds at `x` exactly when
`φ.holds x`. `Formula.kripkeJoyal`: the arrow from the presheaf represented by
`x` to the terminal presheaf factors through the interpretation of `φ` exactly
when `φ.holds x`, which is the Kripke–Joyal forcing relation at the stage `x`.
For a presheaf topos the covers of the Kripke–Joyal clauses are trivial, since
representable presheaves are projective; the clauses are then those of
`Formula.holds`.
-/

namespace DDD

open CategoryTheory Opposite

/-! ## Truth values over a preorder -/

/-- The terminal presheaf on a preorder. -/
def terminalPresheaf (α : Type) [Preorder α] : αᵒᵖ ⥤ Type :=
  (Functor.const αᵒᵖ).obj PUnit

/-- The truth values of the presheaves on a preorder: the subobjects of the
terminal presheaf. -/
abbrev Truth (α : Type) [Preorder α] := Subpresheaf (terminalPresheaf α)

/-- Truth values are the subobjects of the terminal presheaf of the topos. -/
noncomputable def Truth.orderIsoSubobject (α : Type) [Preorder α] :
    Truth α ≃o Subobject (terminalPresheaf α) :=
  Subpresheaf.orderIsoSubobject _

namespace Truth

variable {α : Type} [Preorder α]

/-- A truth value holds at `a`: the terminal presheaf has its element there. -/
def Holds (G : Truth α) (a : α) : Prop := PUnit.unit ∈ G.obj (op a)

theorem holds_iff_mem {G : Truth α} {U : αᵒᵖ} {s : PUnit} :
    s ∈ G.obj U ↔ G.Holds U.unop := by
  cases s
  rfl

theorem Holds.mono {G : Truth α} {a b : α} (h : b ≤ a) (ha : G.Holds a) : G.Holds b :=
  G.map (homOfLE h).op ha

theorem le_iff {G H : Truth α} : G ≤ H ↔ ∀ a, G.Holds a → H.Holds a := by
  rw [Subpresheaf.le_def]
  constructor
  · intro h a ha
    exact h (op a) ha
  · intro h U s hs
    cases s
    exact h U.unop hs

theorem ext_iff_holds {G H : Truth α} : G = H ↔ ∀ a, G.Holds a ↔ H.Holds a := by
  constructor
  · rintro rfl a
    exact Iff.rfl
  · intro h
    exact le_antisymm (le_iff.mpr fun a => (h a).mp) (le_iff.mpr fun a => (h a).mpr)

/-- The truth value of a condition closed downward. -/
def ofDown (P : α → Prop) (hP : ∀ a b, b ≤ a → P a → P b) : Truth α where
  obj U := setOf fun _ => P U.unop
  map i _ h := hP _ _ (leOfHom i.unop) h

@[simp]
theorem holds_ofDown {P : α → Prop} {hP} {a : α} : (ofDown P hP).Holds a ↔ P a := Iff.rfl

@[simp]
theorem holds_top {a : α} : (⊤ : Truth α).Holds a := Set.mem_univ _

@[simp]
theorem not_holds_bot {a : α} : ¬ (⊥ : Truth α).Holds a := Set.notMem_empty _

@[simp]
theorem holds_inf {G H : Truth α} {a : α} : (G ⊓ H).Holds a ↔ G.Holds a ∧ H.Holds a :=
  Iff.rfl

@[simp]
theorem holds_sup {G H : Truth α} {a : α} : (G ⊔ H).Holds a ↔ G.Holds a ∨ H.Holds a :=
  Iff.rfl

theorem holds_sSup {S : Set (Truth α)} {a : α} : (sSup S).Holds a ↔ ∃ G ∈ S, G.Holds a := by
  simp only [Holds, Subpresheaf.sSup_obj, Set.sSup_eq_sUnion, Set.sUnion_image,
    Set.mem_iUnion, exists_prop]

theorem holds_sInf {S : Set (Truth α)} {a : α} : (sInf S).Holds a ↔ ∀ G ∈ S, G.Holds a := by
  simp only [Holds, Subpresheaf.sInf_obj, Set.sInf_eq_sInter, Set.sInter_image,
    Set.mem_iInter]

/-- The Heyting implication: the largest truth value whose meet with `A` is
below `B`. -/
def himp (A B : Truth α) : Truth α := sSup {C | C ⊓ A ≤ B}

theorem holds_himp {A B : Truth α} {a : α} :
    (himp A B).Holds a ↔ ∀ b, b ≤ a → A.Holds b → B.Holds b := by
  rw [himp, holds_sSup]
  constructor
  · rintro ⟨C, hC, hc⟩ b hb hA
    exact le_iff.mp hC b ⟨hc.mono hb, hA⟩
  · intro h
    refine ⟨ofDown (fun a => ∀ b, b ≤ a → A.Holds b → B.Holds b)
      (fun a b hba ha c hcb => ha c (le_trans hcb hba)), ?_, h⟩
    rw [Set.mem_setOf_eq, le_iff]
    rintro b ⟨hb, hA⟩
    exact hb b le_rfl hA

/-- `himp A B` is the Heyting implication of the truth values. -/
theorem le_himp_iff {A B C : Truth α} : C ≤ himp A B ↔ C ⊓ A ≤ B := by
  constructor
  · intro h
    rw [le_iff]
    rintro b ⟨hc, hA⟩
    exact holds_himp.mp (le_iff.mp h b hc) b le_rfl hA
  · intro h
    exact le_sSup h

/-- The largest truth value inside a condition. -/
def interior (P : α → Prop) : Truth α := sSup {G | ∀ a, G.Holds a → P a}

theorem holds_interior {P : α → Prop} {a : α} :
    (interior P).Holds a ↔ ∀ b, b ≤ a → P b := by
  rw [interior, holds_sSup]
  constructor
  · rintro ⟨G, hG, hg⟩ b hb
    exact hG b (hg.mono hb)
  · intro h
    exact ⟨ofDown (fun a => ∀ b, b ≤ a → P b) (fun a b hba ha c hcb => ha c (le_trans hcb hba)),
      fun b hb => hb b le_rfl, h⟩

theorem le_interior_iff {P : α → Prop} {G : Truth α} :
    G ≤ interior P ↔ ∀ a, G.Holds a → P a := by
  constructor
  · intro h a ha
    exact holds_interior.mp (le_iff.mp h a ha) a le_rfl
  · intro h
    exact le_sSup h

/-- The inverse image along a monotone map: precomposition with the functor that
it induces. -/
def comap {β : Type} [Preorder β] (f : α → β) (hf : Monotone f) (G : Truth β) : Truth α where
  obj U := G.obj (op (f U.unop))
  map i _ h := G.map (homOfLE (hf (leOfHom i.unop))).op h

@[simp]
theorem holds_comap {β : Type} [Preorder β] {f : α → β} {hf : Monotone f} {G : Truth β}
    {a : α} : (comap f hf G).Holds a ↔ G.Holds (f a) := Iff.rfl

end Truth

/-! ## Domains of quantification -/

/-- A domain of quantification over a preorder: the elements of `U` that exist
at each point, kept at every point below; a subpresheaf of the constant
presheaf `U`. -/
structure Domain (α : Type) [Preorder α] where
  U : Type
  ext : α → U → Bool
  mono : ∀ a b u, b ≤ a → ext a u = true → ext b u = true

namespace Domain

variable {α : Type} [Preorder α]

/-- The presheaf of a domain: at each point, the elements that exist. -/
def presheaf (D : Domain α) : αᵒᵖ ⥤ Type where
  obj U := {u : D.U // D.ext U.unop u = true}
  map i u := ⟨u.1, D.mono _ _ _ (leOfHom i.unop) u.2⟩

/-- The arrow to the terminal presheaf. -/
def toOne (D : Domain α) : D.presheaf ⟶ terminalPresheaf α where
  app _ _ := PUnit.unit

end Domain

namespace Truth

variable {α : Type} [Preorder α]

/-- The predicate on a domain given by a family of truth values: the elements
`u` that exist at a point where `Φ u` holds. -/
def family (D : Domain α) (Φ : D.U → Truth α) : Subpresheaf D.presheaf where
  obj U := {u | (Φ u.1).Holds U.unop}
  map i _ h := h.mono (leOfHom i.unop)

/-- Weakening a truth value to a domain: its preimage along `D → 1`. -/
def weaken (D : Domain α) (H : Truth α) : Subpresheaf D.presheaf :=
  H.preimage D.toOne

/-- The existential quantifier over a domain: the image along `D → 1`. -/
def any (D : Domain α) (Φ : D.U → Truth α) : Truth α :=
  (family D Φ).image D.toOne

/-- The universal quantifier over a domain: the right adjoint of weakening. -/
def every (D : Domain α) (Φ : D.U → Truth α) : Truth α :=
  sSup {H | weaken D H ≤ family D Φ}

theorem any_le_iff {D : Domain α} {Φ : D.U → Truth α} {H : Truth α} :
    any D Φ ≤ H ↔ family D Φ ≤ weaken D H :=
  Subpresheaf.image_le_iff _ _ _

theorem holds_any {D : Domain α} {Φ : D.U → Truth α} {a : α} :
    (any D Φ).Holds a ↔ ∃ u, D.ext a u = true ∧ (Φ u).Holds a := by
  simp only [any, Holds, Subpresheaf.image_obj, Set.mem_image]
  constructor
  · rintro ⟨u, hu, -⟩
    exact ⟨u.1, u.2, hu⟩
  · rintro ⟨u, hu, hΦ⟩
    exact ⟨⟨u, hu⟩, hΦ, rfl⟩

theorem holds_every {D : Domain α} {Φ : D.U → Truth α} {a : α} :
    (every D Φ).Holds a ↔ ∀ b, b ≤ a → ∀ u, D.ext b u = true → (Φ u).Holds b := by
  rw [every, holds_sSup]
  constructor
  · rintro ⟨H, hH, ha⟩ b hb u hu
    exact hH (op b) (a := ⟨u, hu⟩) (ha.mono hb)
  · intro h
    refine ⟨ofDown (fun a => ∀ b, b ≤ a → ∀ u, D.ext b u = true → (Φ u).Holds b)
      fun a b hba ha c hcb u hu => ha c (le_trans hcb hba) u hu, ?_, h⟩
    rw [Set.mem_setOf_eq, Subpresheaf.le_def]
    intro U u hu
    exact hu U.unop le_rfl u.1 u.2

theorem le_every_iff {D : Domain α} {Φ : D.U → Truth α} {H : Truth α} :
    H ≤ every D Φ ↔ weaken D H ≤ family D Φ := by
  constructor
  · intro h U u hu
    exact holds_every.mp (le_iff.mp h U.unop hu) U.unop le_rfl u.1 u.2
  · intro h
    exact le_sSup h

end Truth

/-! ## The stages of a state space -/

/-- The stages of a state space: its states, with `x ≤ y` when `x` is reachable
from `y`. -/
def StateSpace.Stage (X : StateSpace) : Type := X.S

instance (X : StateSpace) : Preorder X.Stage where
  le x y := X.le y x = true
  le_refl x := X.refl x
  le_trans _ _ _ h₁ h₂ := X.trans _ _ _ h₂ h₁

namespace Truth

variable {X Y : StateSpace}

/-- A truth value that holds at a state holds at every state reachable from it. -/
theorem holds_of_le (G : Truth X.Stage) {x y : X.S} (h : X.le x y = true)
    (hx : G.Holds x) : G.Holds y :=
  Holds.mono (α := X.Stage) (a := x) (b := y) h hx

/-- The inverse image along a monotone map: precomposition with the functor of
stages that it induces. -/
def pull (f : StateMap X Y) (G : Truth Y.Stage) : Truth X.Stage :=
  comap (α := X.Stage) (β := Y.Stage) f.map (fun _ _ h => f.mono _ _ h) G

@[simp]
theorem holds_pull {f : StateMap X Y} {G : Truth Y.Stage} {x : X.Stage} :
    (pull f G).Holds x ↔ G.Holds (f.map x : Y.Stage) := Iff.rfl

/-- The left adjoint of `pull f`. -/
def ex (f : StateMap X Y) (G : Truth X.Stage) : Truth Y.Stage := sInf {H | G ≤ pull f H}

/-- The right adjoint of `pull f`. -/
def all (f : StateMap X Y) (G : Truth X.Stage) : Truth Y.Stage := sSup {H | pull f H ≤ G}

theorem holds_ex {f : StateMap X Y} {G : Truth X.Stage} {y : Y.Stage} :
    (ex f G).Holds y ↔ ∃ x : X.S, Y.le (f.map x) y = true ∧ G.Holds x := by
  rw [ex, holds_sInf]
  constructor
  · intro h
    refine h (ofDown (fun y : Y.Stage => ∃ x : X.S, Y.le (f.map x) y = true ∧
      G.Holds x) fun a b hba ⟨x, hx, hg⟩ => ⟨x, Y.trans _ _ _ hx hba, hg⟩) ?_
    rw [Set.mem_setOf_eq, le_iff]
    intro x hx
    exact ⟨x, Y.refl _, hx⟩
  · rintro ⟨x, hxy, hx⟩ H hH
    exact holds_of_le H hxy (le_iff.mp hH x hx)

theorem holds_all {f : StateMap X Y} {G : Truth X.Stage} {y : Y.Stage} :
    (all f G).Holds y ↔ ∀ x : X.S, Y.le y (f.map x) = true → G.Holds x := by
  rw [all, holds_sSup]
  constructor
  · rintro ⟨H, hH, hy⟩ x hx
    exact le_iff.mp hH x (holds_of_le H hx hy)
  · intro h
    refine ⟨ofDown (fun y : Y.Stage => ∀ x : X.S, Y.le y (f.map x) = true →
      G.Holds x) fun a b hba ha x hx => ha x (Y.trans _ _ _ hba hx), ?_, h⟩
    rw [Set.mem_setOf_eq, le_iff]
    intro x hx
    exact hx x (Y.refl _)

theorem ex_le_iff {f : StateMap X Y} {G : Truth X.Stage} {H : Truth Y.Stage} :
    ex f G ≤ H ↔ G ≤ pull f H := by
  constructor
  · intro h
    rw [le_iff]
    intro x hx
    exact le_iff.mp h _ (holds_ex.mpr ⟨x, Y.refl _, hx⟩)
  · intro h
    exact sInf_le h

theorem le_all_iff {f : StateMap X Y} {G : Truth X.Stage} {H : Truth Y.Stage} :
    H ≤ all f G ↔ pull f H ≤ G := by
  constructor
  · intro h
    rw [le_iff]
    intro x hx
    exact holds_all.mp (le_iff.mp h _ hx) x (Y.refl _)
  · intro h
    exact le_sSup h

end Truth

/-! ## Types of entities -/

/-- The domain of a type of entities: at each state, the entities that exist. -/
def Entities.domain {X : StateSpace} (E : Entities X) : Domain X.Stage where
  U := E.U
  ext x u := E.ext x u
  mono a b u h := E.mono a b u h

/-! ## The interpretation of formulas -/

namespace Formula

/-- The interpretation of a formula: a truth value of the presheaves on the
stages, built by the operations of the topos. -/
def interp : {X : StateSpace} → Formula X → Truth X.Stage
  | _, always p => Truth.interior fun x => p x = true
  | _, top => ⊤
  | _, bot => ⊥
  | _, and φ ψ => φ.interp ⊓ ψ.interp
  | _, or φ ψ => φ.interp ⊔ ψ.interp
  | _, imp φ ψ => Truth.himp φ.interp ψ.interp
  | _, pull f φ => Truth.pull f φ.interp
  | _, ex f φ => Truth.ex f φ.interp
  | _, all f φ => Truth.all f φ.interp
  | _, any E φ => Truth.any E.domain fun u => (φ u).interp
  | _, every E φ => Truth.every E.domain fun u => (φ u).interp

/-- The interpretation of `φ` holds at `x` exactly when `φ` holds at `x`. -/
theorem holds_interp : ∀ {X : StateSpace} (φ : Formula X) (x : X.S),
    φ.interp.Holds x ↔ φ.holds x = true
  | _, always p, x => by
      simp only [interp, Truth.holds_interior, holds, decide_eq_true_eq]
      exact Iff.rfl
  | _, top, x => by simp [interp, holds]
  | _, bot, x => by simp [interp, holds]
  | _, and φ ψ, x => by
      simp only [interp, Truth.holds_inf, holds, Bool.and_eq_true, holds_interp φ,
        holds_interp ψ]
  | _, or φ ψ, x => by
      simp only [interp, Truth.holds_sup, holds, Bool.or_eq_true, holds_interp φ,
        holds_interp ψ]
  | X, imp φ ψ, x => by
      simp only [interp, Truth.holds_himp, holds, decide_eq_true_eq]
      constructor
      · intro h y hy hφ
        exact (holds_interp ψ y).mp (h y hy ((holds_interp φ y).mpr hφ))
      · intro h y hy hφ
        exact (holds_interp ψ y).mpr (h y hy ((holds_interp φ y).mp hφ))
  | _, pull f φ, x => holds_interp φ (f.map x)
  | _, ex f φ, y => by
      simp only [interp, Truth.holds_ex, holds, decide_eq_true_eq]
      exact exists_congr fun x => and_congr Iff.rfl (holds_interp φ x)
  | _, all f φ, y => by
      simp only [interp, Truth.holds_all, holds, decide_eq_true_eq]
      exact forall_congr' fun x => imp_congr Iff.rfl (holds_interp φ x)
  | _, any E φ, x => by
      simp only [interp, Truth.holds_any, holds, decide_eq_true_eq]
      exact exists_congr fun u => and_congr Iff.rfl (holds_interp (φ u) x)
  | _, every E φ, x => by
      simp only [interp, Truth.holds_every, holds, decide_eq_true_eq]
      exact forall_congr' fun y => imp_congr Iff.rfl (forall_congr' fun u =>
        imp_congr Iff.rfl (holds_interp (φ u) y))

/-- Kripke–Joyal: the presheaf represented by the stage `x` maps to the
interpretation of `φ`, over the terminal presheaf, exactly when `φ` holds at
`x`. -/
theorem kripkeJoyal {X : StateSpace} (φ : Formula X) (x : X.S) :
    Nonempty ((yoneda (C := X.Stage)).obj x ⟶ φ.interp.toPresheaf) ↔ φ.holds x = true := by
  rw [← holds_interp]
  constructor
  · rintro ⟨h⟩
    exact Truth.holds_iff_mem.mp (yonedaEquiv h).2
  · intro h
    exact ⟨yonedaEquiv.symm ⟨PUnit.unit, h⟩⟩

end Formula

end DDD
