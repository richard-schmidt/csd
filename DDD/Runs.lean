import DDD.Behaviour
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Runs: behaviour along time

The state spaces of `Behaviour.lean` keep which states are reachable, not the
runs that reach them. This module keeps the runs of a step relation, so that a
condition can depend on the run: inevitability, under an assumption of fairness.

- `Run step`: a sequence of states, each followed by a step from it or by itself.
  Staying is always allowed, so every state has a run.
- `Run.Fair fair`: strong fairness for a set of steps, each fair step from a
  state that recurs is taken again and again. Which steps are fair is declared:
  the steps that the infrastructure guarantees, such as the delivery of an
  event or a timeout, as opposed to the choices of a user.
- `Inevitably step fair p x`: every fair run from `x` reaches `p`.

With every step fair, inevitability of a formula that persists is its double
negation, recoverability (`inevitably_of_not_not`); the converse holds when fair
runs exist from every state (`not_not_of_inevitably`). So the results of
`Behaviour.lean` on `¬¬` become liveness results under full fairness.

With some steps fair, inevitability is decided on the finite space: `stuck`
removes, round by round, the states reachable from `x` where `p` fails and from
which a fair step leaves the set; when nothing remains, every fair run from `x`
reaches `p` (`inevitably_of_stuck`). The states that a fair run avoiding `p`
visits again and again form such a set. `stuckOf` computes the rounds once for all
the states of a list, with the fair successors of each state listed once: when no
state that remains is reachable from `x`, every fair run from `x` reaches `p`
(`inevitably_of_stuckOf`). A state where `p` fails and no fair step
leaves is a counter-example, the run that stays there (`not_inevitably_of_stays`);
a run that stays at a state from some time on is fair when no fair step leaves
that state (`Run.fair_of_stays`).

Gluing along time:

- `comma.step`: the steps of the asynchronous system, a step of the owner or of
  the consumer while the other stands still. `pullback.step`: the steps of the
  synchronous system, in which the two may move together.
- `Delay`: an owner's run and a consumer's run whose view at each time is the
  publication at a time no later. Its states are states of the comma
  (`Delay.state`): the comma of `Behaviour.lean` is what remains of a delay when
  the runs are forgotten. A delay of zero gives states of the pullback
  (`Delay.syncState`).
- Families: a step of a family is a step of one member (`StateSpace.pi.step`). A
  fair run of the family projects to a fair run of each member
  (`Run.proj_fair`), so liveness is checked per aggregate: if each member
  inevitably reaches a condition that persists, all of them do
  (`inevitably_pi`).
-/

namespace DDD

/-- A run of a step relation: a sequence of states, each followed by a step from
it or by itself. -/
structure Run {S : Type} (step : S → S → Bool) where
  state : ℕ → S
  next : ∀ n, state (n + 1) = state n ∨ step (state n) (state (n + 1)) = true

namespace Run

variable {S : Type} {step : S → S → Bool}

/-- The run that stays at `x`. -/
def const (step : S → S → Bool) (x : S) : Run step where
  state _ := x
  next _ := Or.inl rfl

/-- The run that starts at `x` and continues with `r`. -/
def cons (x : S) (r : Run step) (h : r.state 0 = x ∨ step x (r.state 0) = true) : Run step where
  state
    | 0 => x
    | n + 1 => r.state n
  next
    | 0 => h
    | n + 1 => r.next n

/-- The state `x` recurs: the run is at `x` again and again. -/
def Recurs (r : Run step) (x : S) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ r.state n = x

/-- The step from `x` to `y` is taken again and again. -/
def Takes (r : Run step) (x y : S) : Prop :=
  ∀ N, ∃ n, N ≤ n ∧ r.state n = x ∧ r.state (n + 1) = y

/-- Strong fairness for the steps `fair`: each of them, from a state that
recurs, is taken again and again. -/
def Fair (fair : S → S → Bool) (r : Run step) : Prop :=
  ∀ x y, fair x y = true → r.Recurs x → r.Takes x y

/-- The run reaches a state where `p` holds. -/
def Reaches (r : Run step) (p : S → Bool) : Prop :=
  ∃ n, p (r.state n) = true

theorem Takes.recurs {r : Run step} {x y : S} (h : r.Takes x y) : r.Recurs y := by
  intro N
  obtain ⟨n, hn, -, hy⟩ := h N
  exact ⟨n + 1, by omega, hy⟩

theorem Fair.recurs {fair : S → S → Bool} {r : Run step} (hr : r.Fair fair) {x y : S}
    (hxy : fair x y = true) (hx : r.Recurs x) : r.Recurs y :=
  (hr x y hxy hx).recurs

theorem Recurs.exists {r : Run step} {x : S} (h : r.Recurs x) : ∃ n, r.state n = x := by
  obtain ⟨n, -, hn⟩ := h 0
  exact ⟨n, hn⟩

/-- Along a map to a finite set of states, a value taken again and again is the
value of a state that recurs. -/
theorem exists_recurs_of_map {T : Type} [Fintype S] (r : Run step) (f : S → T) (t : T)
    (h : ∀ N, ∃ n, N ≤ n ∧ f (r.state n) = t) : ∃ x, f x = t ∧ r.Recurs x := by
  by_contra hne
  push_neg at hne
  have hN : ∀ x, ∃ N, ∀ n, N ≤ n → f (r.state n) = t → r.state n ≠ x := by
    intro x
    by_cases hx : f x = t
    · have := hne x hx
      simp only [Recurs, not_forall, not_exists, not_and] at this
      obtain ⟨N, hN⟩ := this
      exact ⟨N, fun n hn _ => hN n hn⟩
    · exact ⟨0, fun n _ hn heq => hx (heq ▸ hn)⟩
  choose N hN using hN
  obtain ⟨n, hn, ht⟩ := h (Finset.univ.sup N)
  exact hN (r.state n) n (le_trans (Finset.le_sup (Finset.mem_univ _)) hn) ht rfl

/-- In a finite set of states, some state recurs. -/
theorem exists_recurs [Fintype S] (r : Run step) : ∃ x, r.Recurs x := by
  obtain ⟨x, -, hx⟩ := r.exists_recurs_of_map (fun _ => ()) () fun N => ⟨N, le_rfl, rfl⟩
  exact ⟨x, hx⟩

/-- Along a run, each state is reachable from the earlier ones. -/
theorem le_state {X : StateSpace} {step : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) (r : Run step) {m n : ℕ} (h : m ≤ n) :
    X.le (r.state m) (r.state n) = true := by
  induction n, h using Nat.le_induction with
  | base => exact X.refl _
  | succ n _ ih =>
      rcases r.next n with h | h
      · rw [h]
        exact ih
      · exact X.trans _ _ _ ih (hstep _ _ h)

theorem recurs_cons {x : S} {r : Run step} {h} {y : S} : (r.cons x h).Recurs y ↔ r.Recurs y := by
  constructor
  · intro hr N
    obtain ⟨n, hn, hy⟩ := hr (N + 1)
    cases n with
    | zero => omega
    | succ m => exact ⟨m, by omega, hy⟩
  · intro hr N
    obtain ⟨n, hn, hy⟩ := hr N
    exact ⟨n + 1, by omega, hy⟩

theorem takes_cons {x : S} {r : Run step} {h} {y z : S} :
    (r.cons x h).Takes y z ↔ r.Takes y z := by
  constructor
  · intro hr N
    obtain ⟨n, hn, hy, hz⟩ := hr (N + 1)
    cases n with
    | zero => omega
    | succ m => exact ⟨m, by omega, hy, hz⟩
  · intro hr N
    obtain ⟨n, hn, hy, hz⟩ := hr N
    exact ⟨n + 1, by omega, hy, hz⟩

/-- Fairness is a property of the tail of a run. -/
theorem fair_cons {fair : S → S → Bool} {x : S} {r : Run step} {h} :
    (r.cons x h).Fair fair ↔ r.Fair fair := by
  simp only [Fair, recurs_cons, takes_cons]

/-- With every step fair, a state that recurs leads to every state reachable from
it: each step from it is taken again and again. -/
theorem Fair.recurs_of_reflTransGen {r : Run step} (hr : r.Fair step) {x y : S}
    (hxy : Relation.ReflTransGen (fun a b => step a b = true) x y) (hx : r.Recurs x) :
    r.Recurs y := by
  induction hxy with
  | refl => exact hx
  | tail _ hst ih => exact hr.recurs hst ih

/-- A path of steps from `x` to `y`, then a fair run from `y`: a fair run from `x`
through `y`. -/
theorem exists_through {fair : S → S → Bool} {x y : S}
    (hxy : Relation.ReflTransGen (fun a b => step a b = true) x y)
    (hy : ∃ r : Run step, r.state 0 = y ∧ r.Fair fair) :
    ∃ r : Run step, r.state 0 = x ∧ r.Fair fair ∧ ∃ n, r.state n = y := by
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl =>
      obtain ⟨r, h0, hf⟩ := hy
      exact ⟨r, h0, hf, 0, h0⟩
  | head hab _ ih =>
      obtain ⟨r, h0, hf, n, hn⟩ := ih
      exact ⟨r.cons _ (Or.inr (by rw [h0]; exact hab)), rfl, fair_cons.mpr hf, n + 1, hn⟩

/-- A run that stays at the state of time `N` from then on is fair when no fair
step leaves that state. -/
theorem fair_of_stays {fair : S → S → Bool} (r : Run step) (N : ℕ)
    (hN : ∀ n, N ≤ n → r.state n = r.state N)
    (hx : ∀ y, fair (r.state N) y = true → y = r.state N) : r.Fair fair := by
  intro x y hxy hrx M
  obtain ⟨n, hn, hnx⟩ := hrx N
  have hxN : x = r.state N := by rw [← hnx, hN n hn]
  subst hxN
  obtain rfl := hx y hxy
  exact ⟨max M N, le_max_left _ _, hN _ (le_max_right _ _),
    hN _ (le_trans (le_max_right _ _) (Nat.le_succ _))⟩

end Run

variable {S : Type}

/-- Inevitably `p` from `x`: every run from `x` that is fair for the steps `fair`
reaches `p`. -/
def Inevitably (step fair : S → S → Bool) (p : S → Bool) (x : S) : Prop :=
  ∀ r : Run step, r.state 0 = x → r.Fair fair → r.Reaches p

/-- With every step fair, recoverability is inevitability: if from every state
reachable from `x` a state where `φ` holds is reachable, every fair run from `x`
reaches one. -/
theorem inevitably_of_not_not {X : StateSpace} {step : X.S → X.S → Bool} {k : ℕ}
    (hX : X.GeneratedBy step k) (φ : Formula X) {x : X.S} (h : φ.not.not.holds x = true) :
    Inevitably step step φ.holds x := by
  intro r hr0 hfair
  obtain ⟨y, hy⟩ := r.exists_recurs
  obtain ⟨n, hn⟩ := hy.exists
  have hxy : X.le x y = true := by
    rw [← hr0, ← hn]
    exact r.le_state hX.1 (Nat.zero_le n)
  obtain ⟨z, hyz, hz⟩ := (Formula.holds_not_not φ x).mp h y hxy
  obtain ⟨m, hm⟩ :=
    (hfair.recurs_of_reflTransGen ((StateSpace.le_iff_of_generatedBy hX y z).mp hyz) hy).exists
  exact ⟨m, hm ▸ hz⟩

/-- Conversely, when fair runs exist from every state, inevitability of a formula
that persists is recoverability. -/
theorem not_not_of_inevitably {X : StateSpace} {step : X.S → X.S → Bool} {k : ℕ}
    (hX : X.GeneratedBy step k) (hfair : ∀ y, ∃ r : Run step, r.state 0 = y ∧ r.Fair step)
    (φ : Formula X) {x : X.S} (h : Inevitably step step φ.holds x) :
    φ.not.not.holds x = true := by
  rw [Formula.holds_not_not]
  intro y hxy
  obtain ⟨r, hr0, hrf, m, hm⟩ :=
    Run.exists_through ((StateSpace.le_iff_of_generatedBy hX x y).mp hxy) (hfair y)
  obtain ⟨n, hn⟩ := h r hr0 hrf
  refine ⟨r.state (max m n), ?_, φ.holds_mono (r.le_state hX.1 (le_max_right m n)) hn⟩
  rw [← hm]
  exact r.le_state hX.1 (le_max_left m n)

theorem not_not_iff_inevitably {X : StateSpace} {step : X.S → X.S → Bool} {k : ℕ}
    (hX : X.GeneratedBy step k) (hfair : ∀ y, ∃ r : Run step, r.state 0 = y ∧ r.Fair step)
    (φ : Formula X) (x : X.S) :
    φ.not.not.holds x = true ↔ Inevitably step step φ.holds x :=
  ⟨inevitably_of_not_not hX φ, not_not_of_inevitably hX hfair φ⟩

/-- The states reachable from `x` where `p` fails, from which, after `k` rounds
of removal, no fair step leaves the set. -/
def stuck (X : StateSpace) (fair : X.S → X.S → Bool) (p : X.S → Bool) (x : X.S) :
    ℕ → Finset X.S
  | 0 => Finset.univ.filter fun y => X.le x y = true ∧ p y = false
  | k + 1 =>
      let s := stuck X fair p x k
      s.filter fun y => ∀ z, fair y z = true → z ∈ s

/-- The states that a fair run from `x` that avoids `p` visits again and again
remain in every round. -/
theorem recurs_mem_stuck {X : StateSpace} {step fair : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) {p : X.S → Bool} {x : X.S}
    {r : Run step} (hr0 : r.state 0 = x) (hfair : r.Fair fair)
    (hnot : ∀ n, p (r.state n) = false) :
    ∀ k y, r.Recurs y → y ∈ stuck X fair p x k
  | 0, y, hy => by
      obtain ⟨n, hn⟩ := hy.exists
      simp only [stuck, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hr0, ← hn]
      exact ⟨r.le_state hstep (Nat.zero_le n), hnot n⟩
  | k + 1, y, hy => by
      simp only [stuck, Finset.mem_filter]
      exact ⟨recurs_mem_stuck hstep hr0 hfair hnot k y hy,
        fun z hz => recurs_mem_stuck hstep hr0 hfair hnot k z (hfair.recurs hz hy)⟩

/-- The check of inevitability: when no state remains after some round, every
fair run from `x` reaches `p`. -/
theorem inevitably_of_stuck {X : StateSpace} {step fair : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) {p : X.S → Bool} {x : X.S} {k : ℕ}
    (h : stuck X fair p x k = ∅) : Inevitably step fair p x := by
  intro r hr0 hfair
  by_contra hne
  have hnot : ∀ n, p (r.state n) = false := fun n => by
    by_contra hn
    exact hne ⟨n, by simpa using hn⟩
  obtain ⟨y, hy⟩ := r.exists_recurs
  have := recurs_mem_stuck hstep hr0 hfair hnot k y hy
  rw [h] at this
  exact absurd this (Finset.notMem_empty y)

/-- Rounds of removal on a list of states, each with a list of its fair
successors, at most `k`, stopping when a round removes none: a round keeps the
states whose successors all remain. -/
def stuckRounds {X : StateSpace} : ℕ → List (X.S × List X.S) → List (X.S × List X.S)
  | 0, s => s
  | k + 1, s =>
      let t := s.filter fun q => q.2.all fun z => s.any fun q' => decide (q'.1 = z)
      if t.length = s.length then t else stuckRounds k t

/-- The states where `p` fails from which, after the rounds of removal, no fair
step leaves the set, computed once for all the states of a list. -/
def stuckOf {X : StateSpace} (states : List X.S) (fair : X.S → X.S → Bool) (p : X.S → Bool) :
    List X.S :=
  (stuckRounds states.length
    ((states.filter fun y => !p y).map fun y => (y, states.filter (fair y)))).map (·.1)

/-- The states that a fair run visits again and again remain in every round when
they are in the list it starts from, with fair successors only. -/
theorem recurs_mem_stuckRounds {X : StateSpace} {step fair : X.S → X.S → Bool}
    {r : Run step} (hfair : r.Fair fair) :
    ∀ k (s : List (X.S × List X.S)), (∀ q ∈ s, ∀ z ∈ q.2, fair q.1 z = true) →
      (∀ y, r.Recurs y → ∃ q ∈ s, q.1 = y) →
      ∀ y, r.Recurs y → ∃ q ∈ stuckRounds k s, q.1 = y
  | 0, _, _, hs => hs
  | k + 1, s, hf, hs => by
      let t := s.filter fun q => q.2.all fun z => s.any fun q' => decide (q'.1 = z)
      have hft : ∀ q ∈ t, ∀ z ∈ q.2, fair q.1 z = true := fun q hq =>
        hf q (List.mem_of_mem_filter hq)
      have ht : ∀ y, r.Recurs y → ∃ q ∈ t, q.1 = y := by
        intro y hy
        obtain ⟨q, hq, rfl⟩ := hs y hy
        refine ⟨q, ?_, rfl⟩
        simp only [t, List.mem_filter, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
        exact ⟨hq, fun z hz => hs z (hfair.recurs (hf q hq z hz) hy)⟩
      simp only [stuckRounds]
      split
      · exact ht
      · exact recurs_mem_stuckRounds hfair k t hft ht

/-- The check of inevitability from a list of all the states: when no state of
`stuckOf` is reachable from `x`, every fair run from `x` reaches `p`. -/
theorem inevitably_of_stuckOf {X : StateSpace} {step fair : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) {p : X.S → Bool} {states : List X.S}
    (hall : ∀ y, y ∈ states) {x : X.S} (h : ∀ y ∈ stuckOf states fair p, X.le x y = false) :
    Inevitably step fair p x := by
  intro r hr0 hfair
  by_contra hne
  have hnot : ∀ n, p (r.state n) = false := fun n => by
    by_contra hn
    exact hne ⟨n, by simpa using hn⟩
  obtain ⟨y, hy⟩ := r.exists_recurs
  have hmem : y ∈ stuckOf states fair p := by
    obtain ⟨q, hq, rfl⟩ := recurs_mem_stuckRounds hfair states.length
      ((states.filter fun y => !p y).map fun y => (y, states.filter (fair y)))
      (fun q hq z hz => by
        simp only [List.mem_map, List.mem_filter] at hq
        obtain ⟨y, -, rfl⟩ := hq
        exact (List.mem_filter.mp hz).2)
      (fun z hz => by
        obtain ⟨n, hn⟩ := hz.exists
        refine ⟨(z, states.filter (fair z)), ?_, rfl⟩
        simp only [List.mem_map, List.mem_filter, hall, true_and, Bool.not_eq_true']
        exact ⟨z, by rw [← hn]; exact hnot n, rfl⟩) y hy
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨n, hn⟩ := hy.exists
  have hle : X.le x y = true := by
    rw [← hr0, ← hn]
    exact r.le_state hstep (Nat.zero_le n)
  rw [h y hmem] at hle
  exact Bool.noConfusion hle

/-- A state where `p` fails and from which no fair step leaves: the run that stays
there is fair and never reaches `p`. -/
theorem not_inevitably_of_stays {step fair : S → S → Bool} {p : S → Bool} {x : S}
    (hp : p x = false) (hx : ∀ y, fair x y = true → y = x) : ¬ Inevitably step fair p x := by
  intro h
  have hfair : (Run.const step x).Fair fair := by
    intro y z hyz hy N
    obtain ⟨n, -, hn⟩ := hy 0
    change x = y at hn
    subst hn
    obtain rfl := hx z hyz
    exact ⟨N, le_rfl, rfl, rfl⟩
  obtain ⟨n, hn⟩ := h (Run.const step x) rfl hfair
  change p x = true at hn
  rw [hp] at hn
  exact Bool.false_ne_true hn

section Gluing

variable {A B P : StateSpace}

/-- The steps of the asynchronous system: a step of the owner while the consumer
stands still, or a step of the consumer while the owner stands still. -/
def comma.step (f : StateMap A P) (g : StateMap B P) (stepA : A.S → A.S → Bool)
    (stepB : B.S → B.S → Bool) (q r : (comma f g).S) : Bool :=
  (stepA q.1.1 r.1.1 && decide (q.1.2 = r.1.2)) || (decide (q.1.1 = r.1.1) && stepB q.1.2 r.1.2)

theorem comma.step_le (f : StateMap A P) (g : StateMap B P) {stepA : A.S → A.S → Bool}
    {stepB : B.S → B.S → Bool} (hA : ∀ x y, stepA x y = true → A.le x y = true)
    (hB : ∀ x y, stepB x y = true → B.le x y = true) (q r : (comma f g).S)
    (h : comma.step f g stepA stepB q r = true) : (comma f g).le q r = true := by
  simp only [comma.step, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [comma_le, Bool.and_eq_true]
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨hA _ _ h₁, h₂ ▸ B.refl _⟩
  · exact ⟨h₁ ▸ A.refl _, hB _ _ h₂⟩

/-- The steps of the synchronous system: the owner and the consumer each take a
step or stand still, and not both stand still; the view equals the publication
before and after. -/
def pullback.step (f : StateMap A P) (g : StateMap B P) (stepA : A.S → A.S → Bool)
    (stepB : B.S → B.S → Bool) (q r : (pullback f g).S) : Bool :=
  (stepA q.1.1 r.1.1 || decide (q.1.1 = r.1.1)) && (stepB q.1.2 r.1.2 || decide (q.1.2 = r.1.2)) &&
    !decide (q = r)

theorem pullback.step_le (f : StateMap A P) (g : StateMap B P) {stepA : A.S → A.S → Bool}
    {stepB : B.S → B.S → Bool} (hA : ∀ x y, stepA x y = true → A.le x y = true)
    (hB : ∀ x y, stepB x y = true → B.le x y = true) (q r : (pullback f g).S)
    (h : pullback.step f g stepA stepB q r = true) : (pullback f g).le q r = true := by
  simp only [pullback.step, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rw [pullback_le, Bool.and_eq_true]
  obtain ⟨⟨h₁, h₂⟩, -⟩ := h
  refine ⟨?_, ?_⟩
  · rcases h₁ with h₁ | h₁
    · exact hA _ _ h₁
    · rw [h₁]
      exact A.refl _
  · rcases h₂ with h₂ | h₂
    · exact hB _ _ h₂
    · rw [h₂]
      exact B.refl _

/-- An owner's run and a consumer's run glued with a delay: at each time, the
consumer's view is the publication of the owner at a time no later, and the
delay never goes back. -/
structure Delay {stepA : A.S → A.S → Bool} {stepB : B.S → B.S → Bool} (f : StateMap A P)
    (g : StateMap B P) (ra : Run stepA) (rb : Run stepB) where
  time : ℕ → ℕ
  mono : Monotone time
  le : ∀ t, time t ≤ t
  view : ∀ t, g.map (rb.state t) = f.map (ra.state (time t))

variable {stepA : A.S → A.S → Bool} {stepB : B.S → B.S → Bool} {f : StateMap A P}
  {g : StateMap B P} {ra : Run stepA} {rb : Run stepB}

/-- The states of a delayed pair are asynchronous states: the comma is what
remains of a delay when the runs are forgotten. -/
def Delay.state (hA : ∀ x y, stepA x y = true → A.le x y = true) (δ : Delay f g ra rb)
    (t : ℕ) : (comma f g).S :=
  ⟨(ra.state t, rb.state t), by
    rw [δ.view t]
    exact f.mono _ _ (ra.le_state hA (δ.le t))⟩

/-- A delayed state is consistent when the publication has not changed since the
time the consumer sees. -/
theorem Delay.consistent_iff (hA : ∀ x y, stepA x y = true → A.le x y = true)
    (δ : Delay f g ra rb) (t : ℕ) :
    comma.consistent f g (δ.state hA t) = true ↔
      f.map (ra.state t) = f.map (ra.state (δ.time t)) := by
  simp only [comma.consistent, Delay.state, decide_eq_true_eq, δ.view t]

/-- A delay of zero gives synchronous states. -/
def Delay.syncState (δ : Delay f g ra rb) (h0 : ∀ t, δ.time t = t) (t : ℕ) :
    (pullback f g).S :=
  ⟨(ra.state t, rb.state t), by
    change f.map (ra.state t) = g.map (rb.state t)
    rw [δ.view t, h0]⟩

end Gluing

section Families

variable {I : Type} [Fintype I] [DecidableEq I] {X : StateSpace}

/-- A step of a family: a step of one member, the others standing still. -/
def StateSpace.pi.step (step : X.S → X.S → Bool) (s t : (StateSpace.pi I X).S) : Bool :=
  decide (∃ i, step (s i) (t i) = true ∧ ∀ j, j ≠ i → s j = t j)

theorem StateSpace.pi.step_le {step : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) (s t : (StateSpace.pi I X).S)
    (h : StateSpace.pi.step step s t = true) : (StateSpace.pi I X).le s t = true := by
  simp only [StateSpace.pi.step, decide_eq_true_eq] at h
  obtain ⟨i, hi, hj⟩ := h
  rw [StateSpace.pi_le]
  intro j
  by_cases hji : j = i
  · subst hji
    exact hstep _ _ hi
  · rw [hj j hji]
    exact X.refl _

/-- The run of the member `i` of a family. -/
def Run.proj {step : X.S → X.S → Bool} (r : Run (StateSpace.pi.step (I := I) step)) (i : I) :
    Run step where
  state n := r.state n i
  next n := by
    rcases r.next n with h | h
    · left
      rw [h]
    · simp only [StateSpace.pi.step, decide_eq_true_eq] at h
      obtain ⟨j, hj, hother⟩ := h
      by_cases hij : i = j
      · subst hij
        exact Or.inr hj
      · exact Or.inl (hother i hij).symm

/-- A fair run of a family projects to a fair run of each member. -/
theorem Run.proj_fair {step fair : X.S → X.S → Bool}
    {r : Run (StateSpace.pi.step (I := I) step)} (hr : r.Fair (StateSpace.pi.step fair))
    (i : I) : (r.proj i).Fair fair := by
  intro x y hxy hx
  obtain ⟨s, hsi, hs⟩ := r.exists_recurs_of_map (fun s => s i) x hx
  have hfair : StateSpace.pi.step fair s (Function.update s i y) = true := by
    simp only [StateSpace.pi.step, decide_eq_true_eq]
    refine ⟨i, by simp only [Function.update_self]; rw [hsi]; exact hxy, fun j hj => ?_⟩
    rw [Function.update_of_ne hj]
  intro N
  obtain ⟨n, hn, h1, h2⟩ := hr s _ hfair hs N
  refine ⟨n, hn, ?_, ?_⟩
  · change r.state n i = x
    rw [h1, hsi]
  · change r.state (n + 1) i = y
    rw [h2, Function.update_self]

/-- What is inevitable for a member alone is inevitable for it in the family. -/
theorem inevitably_proj {step fair : X.S → X.S → Bool} {p : X.S → Bool}
    (s : (StateSpace.pi I X).S) (i : I) (h : Inevitably step fair p (s i)) :
    Inevitably (StateSpace.pi.step step) (StateSpace.pi.step fair) (fun t => p (t i)) s := by
  intro r hr0 hfair
  exact h (r.proj i) (by change r.state 0 i = s i; rw [hr0]) (r.proj_fair hfair i)

/-- Liveness per aggregate: if each member inevitably reaches a condition that
persists, every fair run of the family reaches a state where all members satisfy
it. -/
theorem inevitably_pi {step fair : X.S → X.S → Bool}
    (hstep : ∀ x y, step x y = true → X.le x y = true) (p : X.S → Bool)
    (hp : ∀ x y, X.le x y = true → p x = true → p y = true) (s : (StateSpace.pi I X).S)
    [∀ t : (StateSpace.pi I X).S, Decidable (∀ i, p (t i) = true)]
    (h : ∀ i, Inevitably step fair p (s i)) :
    Inevitably (StateSpace.pi.step step) (StateSpace.pi.step fair)
      (fun t => decide (∀ i, p (t i) = true)) s := by
  intro r hr0 hfair
  have : ∀ i, ∃ n, p (r.state n i) = true := fun i =>
    inevitably_proj s i (h i) r hr0 hfair
  choose n hn using this
  refine ⟨Finset.univ.sup n, ?_⟩
  simp only [decide_eq_true_eq]
  intro i
  exact hp _ _ ((r.proj i).le_state hstep (Finset.le_sup (Finset.mem_univ i))) (hn i)

end Families

end DDD
