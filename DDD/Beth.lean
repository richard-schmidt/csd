import DDD.Runs
import DDD.KripkeJoyal
import Mathlib.CategoryTheory.Sites.Subsheaf

/-!
# Beth semantics: inevitability as a sheaf condition

`KripkeJoyal.lean` interprets formulas in the presheaves on a state space, where
a formula holds when it holds now and later. Over the tree of runs, the sheaves
for the bar topology interpret the same formulas so that a formula holds when it
becomes true on every run: Beth semantics. A choice of runs, such as the fair
runs, is a choice of topology.

- `Node step`: a node of the tree of runs of a step relation, a run up to time
  `len`; `u ≤ v` when `u` extends `v`. A run passes through a node
  (`Run.Through`) and through each of its prefixes (`Run.prefix`).
- `barTopology R`: for a set of runs `R`, a sieve covers a node when every run of
  `R` through the node passes through a node of the sieve. It is a Grothendieck
  topology for every `R`. Fewer runs give more covers (`barTopology_anti`), so
  each further fairness assumption enlarges the topology
  (`barTopology_fair_mono`).
- `Barred R u P`: every run of `R` through `u` passes through a node after `u`
  where `P` holds. The closure of a truth value for the bar topology,
  Mathlib's `Subpresheaf.sheafify`, holds at `u` exactly when the truth value is
  barred at `u` (`holds_sheafify`), and a truth value is a sheaf exactly when it
  holds where it is barred (`isSheaf_iff_closed`).
- `LocalFormula X`: the formulas of `Behaviour.lean` over one state space, the
  connectives and the quantifiers over types of entities.
- `LocalFormula.beth`: Beth forcing at a node. An atom `always p` and an
  existential are forced when they are barred; a disjunction when every run
  reaches a node that forces one of its sides, which may differ from run to run;
  `⊥` when no run of `R` passes through the node; implication and the universal
  quantifier as in Kripke semantics, along extensions.
- `LocalFormula.sheafInterp`: the interpretation in the sheaves for the bar
  topology: atoms are the closures of the Kripke–Joyal truth values read at the
  last state, joins and existentials are closed, and meets, implications and
  universals are those of the presheaves, which are closed when their parts are.

`beth_iff_sheafInterp`: Beth forcing is the sheaf interpretation, at every node.
`isSheaf_sheafInterp`: every interpretation is a subsheaf of the terminal sheaf.
`beth_always_of_holds`: an atom that holds at the last state of a node is forced
there. `beth_always_root`: for the fair runs, an atom is forced at the root of a
state `x` exactly when it is inevitable from `x`, in the sense of `Runs.lean`.
-/

namespace DDD

open CategoryTheory Opposite

variable {S : Type} {step : S → S → Bool}

/-- A node of the tree of runs: a run up to time `len`. The states after `len` are
not part of the node. -/
structure Node (step : S → S → Bool) where
  len : ℕ
  state : ℕ → S
  next : ∀ i, i < len → state (i + 1) = state i ∨ step (state i) (state (i + 1)) = true

namespace Node

/-- `u ≤ v`: the node `u` extends the node `v`. -/
instance : Preorder (Node step) where
  le u v := v.len ≤ u.len ∧ ∀ i, i ≤ v.len → u.state i = v.state i
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨le_trans h₂.1 h₁.1, fun i hi => (h₁.2 i (le_trans hi h₂.1)).trans (h₂.2 i hi)⟩

/-- The last state of a node. -/
def last (u : Node step) : S := u.state u.len

/-- The node of a single state. -/
def root (step : S → S → Bool) (x : S) : Node step where
  len := 0
  state _ := x
  next _ h := absurd h (Nat.not_lt_zero _)

/-- Along an extension, the last state is reachable from the last state of the
node extended. -/
theorem le_last {X : StateSpace} {step : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) {u v : Node step} (h : v ≤ u) :
    X.le u.last v.last = true := by
  have key : ∀ n, u.len ≤ n → n ≤ v.len → X.le (v.state u.len) (v.state n) = true := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => X.refl _
    | succ n _ ih =>
        intro hle
        have h' := ih (by omega)
        rcases v.next n (by omega) with hs | hs
        · rw [hs]
          exact h'
        · exact X.trans _ _ _ h' (hstep _ _ hs)
  change X.le (u.state u.len) (v.state v.len) = true
  rw [← h.2 u.len le_rfl]
  exact key v.len h.1 le_rfl

/-- The last state, as a monotone map to the stages of the state space. -/
theorem last_mono {X : StateSpace} {step : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) :
    @Monotone (Node step) X.Stage _ _ fun v => v.last :=
  fun _ _ h => le_last hstep h

end Node

namespace Run

/-- The run passes through the node. -/
def Through (r : Run step) (u : Node step) : Prop :=
  ∀ i, i ≤ u.len → r.state i = u.state i

/-- The states of a run up to time `n`. -/
def «prefix» (r : Run step) (n : ℕ) : Node step where
  len := n
  state := r.state
  next i _ := r.next i

theorem through_prefix (r : Run step) (n : ℕ) : r.Through (r.prefix n) := fun _ _ => rfl

theorem prefix_le {r : Run step} {u : Node step} (h : r.Through u) {n : ℕ} (hn : u.len ≤ n) :
    r.prefix n ≤ u :=
  ⟨hn, h⟩

theorem prefix_mono (r : Run step) {m n : ℕ} (h : m ≤ n) : r.prefix n ≤ r.prefix m :=
  ⟨h, fun _ _ => rfl⟩

theorem Through.of_le {r : Run step} {u v : Node step} (h : r.Through v) (hvu : v ≤ u) :
    r.Through u :=
  fun i hi => (h i (le_trans hi hvu.1)).trans (hvu.2 i hi)

theorem through_root {r : Run step} {x : S} : r.Through (Node.root step x) ↔ r.state 0 = x := by
  constructor
  · intro h
    exact h 0 le_rfl
  · intro h i hi
    obtain rfl : i = 0 := by
      change i ≤ 0 at hi
      omega
    exact h

/-- Strong fairness for more steps is a stronger condition. -/
theorem Fair.mono {fair fair' : S → S → Bool} (h : ∀ x y, fair x y = true → fair' x y = true)
    {r : Run step} (hr : r.Fair fair') : r.Fair fair :=
  fun x y hxy hx => hr x y (h x y hxy) hx

end Run

/-- Every run of `R` through `u` passes through a node after `u` where `P`
holds. -/
def Barred (R : Run step → Prop) (u : Node step) (P : Node step → Prop) : Prop :=
  ∀ r, R r → r.Through u → ∃ n, r.prefix n ≤ u ∧ P (r.prefix n)

theorem Barred.mono {R : Run step → Prop} {u : Node step} {P Q : Node step → Prop}
    (h : ∀ v, P v → Q v) (hP : Barred R u P) : Barred R u Q := by
  intro r hR hr
  obtain ⟨n, hn, hp⟩ := hP r hR hr
  exact ⟨n, hn, h _ hp⟩

theorem Barred.congr {R : Run step → Prop} {u : Node step} {P Q : Node step → Prop}
    (h : ∀ v, P v ↔ Q v) : Barred R u P ↔ Barred R u Q :=
  ⟨Barred.mono fun v => (h v).mp, Barred.mono fun v => (h v).mpr⟩

/-- In a preorder, whether a sieve contains an arrow depends only on its
source. -/
theorem sieve_arrows_thin {α : Type} [Preorder α] {u w : α} (T : Sieve u) {f g : w ⟶ u}
    (h : T.arrows f) : T.arrows g := by
  rwa [Subsingleton.elim g f]

/-- The bar topology of a set of runs: a sieve covers a node when every run of
`R` through the node passes through a node of the sieve. -/
def barTopology (R : Run step → Prop) : GrothendieckTopology (Node step) where
  sieves u := {T | ∀ r, R r → r.Through u → ∃ n, ∃ h : r.prefix n ≤ u, T.arrows (homOfLE h)}
  top_mem' u r _ hr := ⟨u.len, r.prefix_le hr le_rfl, trivial⟩
  pullback_stable' := by
    intro u v T f hT r hR hr
    obtain ⟨n, hn, hTn⟩ := hT r hR (hr.of_le (leOfHom f))
    refine ⟨max n v.len, r.prefix_le hr (le_max_right _ _), ?_⟩
    have h := T.downward_closed hTn (homOfLE (r.prefix_mono (le_max_left n v.len)))
    rw [Sieve.pullback_apply]
    exact sieve_arrows_thin T h
  transitive' := by
    intro u T hT T' hT' r hR hr
    obtain ⟨n, hn, hTn⟩ := hT r hR hr
    obtain ⟨m, hm, hm'⟩ := hT' hTn r hR (r.through_prefix n)
    refine ⟨m, le_trans hm hn, ?_⟩
    rw [Sieve.pullback_apply] at hm'
    exact sieve_arrows_thin T' hm'

/-- Fewer runs, more covers. -/
theorem barTopology_anti {R R' : Run step → Prop} (h : ∀ r, R r → R' r) :
    barTopology R' ≤ barTopology R := by
  rw [GrothendieckTopology.le_def]
  intro u T hT r hR hr
  exact hT r (h r hR) hr

/-- Assuming more steps fair leaves fewer fair runs and enlarges the topology. -/
theorem barTopology_fair_mono {fair fair' : S → S → Bool}
    (h : ∀ x y, fair x y = true → fair' x y = true) :
    barTopology (fun r : Run step => r.Fair fair) ≤
      barTopology (fun r : Run step => r.Fair fair') :=
  barTopology_anti fun _ hr => hr.mono h

/-! ## Closure for the bar topology -/

/-- The terminal presheaf is a sheaf for every topology. -/
theorem isSheaf_terminalPresheaf {α : Type} [Preorder α] (J : GrothendieckTopology α) :
    Presieve.IsSheaf J (terminalPresheaf α) := by
  intro _ _ _ x _
  exact ⟨PUnit.unit, fun _ _ _ => rfl, fun _ _ => rfl⟩

variable {R : Run step → Prop}

theorem holds_sheafify {G : Truth (Node step)} {u : Node step} :
    Truth.Holds (G.sheafify (barTopology R)) u ↔ Barred R u G.Holds := by
  constructor
  · intro h r hR hr
    obtain ⟨n, hn, hG⟩ := h r hR hr
    exact ⟨n, hn, hG⟩
  · intro h r hR hr
    obtain ⟨n, hn, hG⟩ := h r hR hr
    exact ⟨n, hn, hG⟩

/-- A truth value is a sheaf for the bar topology exactly when it holds where it
is barred. -/
theorem isSheaf_iff_closed (G : Truth (Node step)) :
    Presieve.IsSheaf (barTopology R) G.toPresheaf ↔ ∀ u, Barred R u G.Holds → G.Holds u := by
  rw [Subpresheaf.isSheaf_iff G (isSheaf_terminalPresheaf _)]
  constructor
  · intro h u hu
    exact h (op u) PUnit.unit (holds_sheafify.mpr hu)
  · intro h U s hs
    cases s
    exact h U.unop (holds_sheafify.mp hs)

theorem closed_inf {A B : Truth (Node step)} (hA : ∀ u, Barred R u A.Holds → A.Holds u)
    (hB : ∀ u, Barred R u B.Holds → B.Holds u) (u : Node step)
    (h : Barred R u (A ⊓ B).Holds) : (A ⊓ B).Holds u :=
  ⟨hA u (h.mono fun _ hv => hv.1), hB u (h.mono fun _ hv => hv.2)⟩

/-- An implication into a sheaf is a sheaf. -/
theorem closed_himp {A B : Truth (Node step)} (hB : ∀ u, Barred R u B.Holds → B.Holds u)
    (u : Node step) (h : Barred R u (Truth.himp A B).Holds) : (Truth.himp A B).Holds u := by
  rw [Truth.holds_himp]
  intro v hvu hA
  apply hB v
  intro r hR hr
  obtain ⟨n, hn, hn'⟩ := h r hR (hr.of_le hvu)
  refine ⟨max n v.len, r.prefix_le hr (le_max_right _ _), ?_⟩
  exact Truth.holds_himp.mp hn' _ (r.prefix_mono (le_max_left _ _))
    (hA.mono (r.prefix_le hr (le_max_right _ _)))

/-- A universal over a family of sheaves is a sheaf. -/
theorem closed_every {D : Domain (Node step)} {Φ : D.U → Truth (Node step)}
    (hΦ : ∀ e u, Barred R u (Φ e).Holds → (Φ e).Holds u) (u : Node step)
    (h : Barred R u (Truth.every D Φ).Holds) : (Truth.every D Φ).Holds u := by
  rw [Truth.holds_every]
  intro v hvu e he
  apply hΦ e v
  intro r hR hr
  obtain ⟨n, hn, hn'⟩ := h r hR (hr.of_le hvu)
  refine ⟨max n v.len, r.prefix_le hr (le_max_right _ _), ?_⟩
  exact Truth.holds_every.mp hn' _ (r.prefix_mono (le_max_left _ _)) e
    (D.mono _ _ _ (r.prefix_le hr (le_max_right _ _)) he)

/-! ## Formulas over one state space -/

/-- The formulas of `Behaviour.lean` over one state space: the connectives and
the quantifiers over types of entities, without the maps to other spaces. -/
inductive LocalFormula (X : StateSpace) : Type 1 where
  | always (p : X.S → Bool)
  | top
  | bot
  | and (φ ψ : LocalFormula X)
  | or (φ ψ : LocalFormula X)
  | imp (φ ψ : LocalFormula X)
  | any (E : Entities X) (φ : E.U → LocalFormula X)
  | every (E : Entities X) (φ : E.U → LocalFormula X)

namespace LocalFormula

variable {X : StateSpace}

/-- The formula of `Behaviour.lean`. -/
def toFormula : LocalFormula X → Formula X
  | always p => .always p
  | top => .top
  | bot => .bot
  | and φ ψ => .and φ.toFormula ψ.toFormula
  | or φ ψ => .or φ.toFormula ψ.toFormula
  | imp φ ψ => .imp φ.toFormula ψ.toFormula
  | any E φ => .any E fun u => (φ u).toFormula
  | every E φ => .every E fun u => (φ u).toFormula

variable {step : X.S → X.S → Bool}

/-- Beth forcing at a node of the tree of runs, for the runs `R`. -/
def beth (R : Run step → Prop) : LocalFormula X → Node step → Prop
  | always p, u => Barred R u fun v => (Formula.always p).holds v.last = true
  | top, _ => True
  | bot, u => Barred R u fun _ => False
  | and φ ψ, u => φ.beth R u ∧ ψ.beth R u
  | or φ ψ, u => Barred R u fun v => φ.beth R v ∨ ψ.beth R v
  | imp φ ψ, u => ∀ v, v ≤ u → φ.beth R v → ψ.beth R v
  | any E φ, u => Barred R u fun v => ∃ e, E.ext v.last e = true ∧ (φ e).beth R v
  | every E φ, u => ∀ v, v ≤ u → ∀ e, E.ext v.last e = true → (φ e).beth R v

/-- A type of entities over the tree: the entities that exist at the last
state. -/
def _root_.DDD.Entities.onTree (E : Entities X)
    (hstep : ∀ x y, step x y = true → X.le x y = true) : Domain (Node step) where
  U := E.U
  ext v e := E.ext v.last e
  mono _ _ e h := E.mono _ _ e (Node.le_last hstep h)

variable (hstep : ∀ x y, step x y = true → X.le x y = true)

/-- The interpretation in the sheaves for the bar topology. -/
def sheafInterp (R : Run step → Prop) : LocalFormula X → Truth (Node step)
  | always p =>
      (Truth.comap _ (Node.last_mono hstep) (Formula.always p).interp).sheafify (barTopology R)
  | top => ⊤
  | bot => (⊥ : Truth (Node step)).sheafify (barTopology R)
  | and φ ψ => φ.sheafInterp R ⊓ ψ.sheafInterp R
  | or φ ψ => (φ.sheafInterp R ⊔ ψ.sheafInterp R).sheafify (barTopology R)
  | imp φ ψ => Truth.himp (φ.sheafInterp R) (ψ.sheafInterp R)
  | any E φ =>
      (Truth.any (E.onTree hstep) fun e => (φ e).sheafInterp R).sheafify (barTopology R)
  | every E φ => Truth.every (E.onTree hstep) fun e => (φ e).sheafInterp R

/-- Beth forcing is the interpretation in the sheaves for the bar topology. -/
theorem beth_iff_sheafInterp (R : Run step → Prop) :
    ∀ (φ : LocalFormula X) (u : Node step), φ.beth R u ↔ (φ.sheafInterp hstep R).Holds u
  | always p, u => by
      rw [sheafInterp, holds_sheafify, beth]
      exact Barred.congr fun v => (Formula.holds_interp (.always p) v.last).symm
  | top, u => by simp [beth, sheafInterp]
  | bot, u => by
      rw [sheafInterp, holds_sheafify, beth]
      exact Barred.congr fun v => by simp
  | and φ ψ, u => by
      rw [sheafInterp, Truth.holds_inf, beth, beth_iff_sheafInterp R φ u,
        beth_iff_sheafInterp R ψ u]
  | or φ ψ, u => by
      rw [sheafInterp, holds_sheafify, beth]
      exact Barred.congr fun v => by
        rw [Truth.holds_sup, beth_iff_sheafInterp R φ v, beth_iff_sheafInterp R ψ v]
  | imp φ ψ, u => by
      rw [sheafInterp, Truth.holds_himp, beth]
      exact forall_congr' fun v => imp_congr Iff.rfl
        (imp_congr (beth_iff_sheafInterp R φ v) (beth_iff_sheafInterp R ψ v))
  | any E φ, u => by
      rw [sheafInterp, holds_sheafify, beth]
      exact Barred.congr fun v => by
        rw [Truth.holds_any]
        exact exists_congr fun e => and_congr Iff.rfl (beth_iff_sheafInterp R (φ e) v)
  | every E φ, u => by
      rw [sheafInterp, Truth.holds_every, beth]
      exact forall_congr' fun v => imp_congr Iff.rfl (forall_congr' fun e =>
        imp_congr Iff.rfl (beth_iff_sheafInterp R (φ e) v))

/-- Every interpretation is closed for the bar topology. -/
theorem closed_sheafInterp (R : Run step → Prop) :
    ∀ (φ : LocalFormula X) (u : Node step),
      Barred R u (φ.sheafInterp hstep R).Holds → (φ.sheafInterp hstep R).Holds u
  | always _, u, h => (isSheaf_iff_closed _).mp
      (Subpresheaf.sheafify_isSheaf _ (isSheaf_terminalPresheaf _)) u h
  | top, _, _ => Truth.holds_top
  | bot, u, h => (isSheaf_iff_closed _).mp
      (Subpresheaf.sheafify_isSheaf _ (isSheaf_terminalPresheaf _)) u h
  | and φ ψ, u, h =>
      closed_inf (closed_sheafInterp R φ) (closed_sheafInterp R ψ) u h
  | or _ _, u, h => (isSheaf_iff_closed _).mp
      (Subpresheaf.sheafify_isSheaf _ (isSheaf_terminalPresheaf _)) u h
  | imp _ ψ, u, h => closed_himp (closed_sheafInterp R ψ) u h
  | any _ _, u, h => (isSheaf_iff_closed _).mp
      (Subpresheaf.sheafify_isSheaf _ (isSheaf_terminalPresheaf _)) u h
  | every _ φ, u, h => closed_every (fun e => closed_sheafInterp R (φ e)) u h

/-- Every interpretation is a subsheaf of the terminal sheaf. -/
theorem isSheaf_sheafInterp (R : Run step → Prop) (φ : LocalFormula X) :
    Presieve.IsSheaf (barTopology R) (φ.sheafInterp hstep R).toPresheaf :=
  (isSheaf_iff_closed _).mpr (closed_sheafInterp hstep R φ)

end LocalFormula

/-- An atom that holds at the last state of a node is forced there. -/
theorem beth_always_of_holds {X : StateSpace} {step : X.S → X.S → Bool} {R : Run step → Prop}
    {p : X.S → Bool} {u : Node step} (h : (Formula.always p).holds u.last = true) :
    (LocalFormula.always p).beth R u := by
  intro r _ hr
  refine ⟨u.len, r.prefix_le hr le_rfl, ?_⟩
  change (Formula.always p).holds (r.state u.len) = true
  rw [hr u.len le_rfl]
  exact h

/-- For the fair runs, an atom is forced at the root of `x` exactly when it is
inevitable from `x`. -/
theorem beth_always_root {X : StateSpace} {step fair : X.S → X.S → Bool} (p : X.S → Bool)
    (x : X.S) :
    (LocalFormula.always p).beth (fun r : Run step => r.Fair fair) (Node.root step x) ↔
      Inevitably step fair (Formula.always p).holds x := by
  constructor
  · intro h r hr0 hfair
    obtain ⟨n, -, hn⟩ := h r hfair (Run.through_root.mpr hr0)
    exact ⟨n, hn⟩
  · intro h r hfair hr
    obtain ⟨n, hn⟩ := h r (Run.through_root.mp hr) hfair
    exact ⟨n, r.prefix_le hr (Nat.zero_le n), hn⟩

end DDD
