import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation

/-!
# Behaviour: abstract state spaces and their logic

A first, finite model of behaviour, in which a context is described by the states
it can be in and which of them it can reach, not by the values it computes.

- `StateSpace`: an abstract state space, a finite set of states preordered by
  reachability; a thin category. `GeneratedBy` checks that a step relation
  generates the order (`le_iff_of_generatedBy`).
- `StateMap`: a monotone map, such as the restriction of the states of a context
  to its published language, or a consumer's view of that language.
- `Entities`: a type of entities over a state space, the entities of a finite
  universe that exist at each state; an entity that exists keeps existing along
  reachability.
- `Formula`: a language over a state space, with the intuitionistic
  connectives, along a map `f` reindexing `pull f` and the quantifiers `ex f` and
  `all f`, and over a type of entities the quantifiers `any` and `every`, which
  bind by functions. `Formula.holds` is the forcing relation of Kripke semantics:
  a formula holds at a state when it holds at every state reachable from there,
  so truth persists along reachability (`holds_mono`). This is a fragment of the
  internal language of the copresheaves on the state space, whose types here are
  subobjects of constant copresheaves, and `holds` is its Kripke–Joyal semantics;
  the correspondence is stated here, not proved.
- Negation reads as safety and double negation as recoverability: `¬¬φ` holds at
  `x` when from every state reachable from `x` a state where `φ` holds is
  reachable (`holds_not_not`).
- `ex f ⊣ pull f ⊣ all f` on the propositions (`ex_le_iff`, `le_all_iff`).

Two contexts that share a published language `P`, an owner `A` with its
publication `f : A → P` and a consumer `B` with its view `g : B → P`, glue in two
ways.

- `comma f g`, asynchronous: the consumer's view is at or behind the
  publication, `g b ≤ f a`. The lax limit, the comma category of thin
  categories. Its consistent states, where the view equals the publication, are
  the image of the pullback (`pullback.toComma`).
- `pullback f g`, synchronous: the view equals the publication. The pullback of
  thin categories.

A map `Follows` when every move from the image of a state is the image of a move
of that state. For a consumer's view, the consumer can match every move of the
publication from its current view. Then:

- the asynchronous system can always restore consistency, by moves of the
  consumer alone (`comma_restorable`); `comma.settles` is the formula `¬¬□` of
  consistency, which states that it can be restored for good;
- the synchronous system leaves the owner free: its owner part follows
  (`pullback_fst_follows`), as the owner part of the asynchronous system always
  does (`comma_fst_follows`).

Along a map that follows, a condition about a part says the same as that
condition about the system (`Formula.pull_always`); along one that does not, the
system narrows the part and reaches fewer of its states.

Reasoning through the published language is complete when the Beck–Chevalley
condition holds: what the system says about the owner, given a proposition about
the consumer, is what the publication says about the view. It holds for the
comma always (`comma_beckChevalley`), and for the pullback when the consumer
follows or the owner `Explains` every earlier publication
(`pullback_beckChevalley_of_follows`, `pullback_beckChevalley_of_explains`).

Aggregates are independent: the states of a family of aggregates indexed by a
finite type are the families of their states (`StateSpace.pi`), each member moves
alone (`pi.proj_follows`), and the members form a type of entities, all of them
(`pi.members`) or those that exist (`pi.alive`). Reasoning per aggregate is then
complete: a formula holds of every member exactly when it holds of each
(`holds_every_members`, `holds_every_alive`), and so does its recoverability,
`¬¬` of the formula for every member (`holds_not_not_every_members`,
`holds_not_not_every_alive`). A rule across the members narrows the family to a
subspace (`StateSpace.sub`), along which this no longer holds.
-/

namespace DDD

/-- Reachability in at most `k` steps of a step relation. -/
def reachIn {S : Type} [Fintype S] [DecidableEq S] (step : S → S → Bool) :
    ℕ → S → S → Bool
  | 0, x, y => decide (x = y)
  | k + 1, x, y => decide (x = y) || decide (∃ z, step x z = true ∧ reachIn step k z y = true)

theorem reachIn_sound {S : Type} [Fintype S] [DecidableEq S] {step : S → S → Bool} :
    ∀ {k : ℕ} {x y : S}, reachIn step k x y = true →
      Relation.ReflTransGen (fun a b => step a b = true) x y
  | 0, x, y, h => by
      simp only [reachIn, decide_eq_true_eq] at h
      subst h
      exact .refl
  | k + 1, x, y, h => by
      simp only [reachIn, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨z, hz, h⟩
      · subst h
        exact .refl
      · exact Relation.ReflTransGen.head hz (reachIn_sound h)

/-- An abstract state space: a finite set of states, preordered by
reachability. -/
structure StateSpace where
  S : Type
  [fin : Fintype S]
  [deq : DecidableEq S]
  le : S → S → Bool
  refl : ∀ x, le x x = true
  trans : ∀ x y z, le x y = true → le y z = true → le x z = true

attribute [instance] StateSpace.fin StateSpace.deq

namespace StateSpace

/-- The step relation `step` generates the order: each step is in the order, and
each pair in the order is joined by at most `k` steps. -/
def GeneratedBy (X : StateSpace) (step : X.S → X.S → Bool) (k : ℕ) : Prop :=
  (∀ x y, step x y = true → X.le x y = true) ∧
    ∀ x y, X.le x y = true → reachIn step k x y = true

instance (X : StateSpace) (step : X.S → X.S → Bool) (k : ℕ) :
    Decidable (X.GeneratedBy step k) := by
  unfold GeneratedBy
  infer_instance

/-- An order generated by a step relation is its reflexive transitive closure. -/
theorem le_iff_of_generatedBy {X : StateSpace} {step : X.S → X.S → Bool} {k : ℕ}
    (h : X.GeneratedBy step k) (x y : X.S) :
    X.le x y = true ↔ Relation.ReflTransGen (fun a b => step a b = true) x y := by
  constructor
  · intro hxy
    exact reachIn_sound (h.2 x y hxy)
  · intro hr
    induction hr with
    | refl => exact X.refl x
    | tail _ hst ih => exact X.trans _ _ _ ih (h.1 _ _ hst)

end StateSpace

/-- A monotone map of state spaces. -/
structure StateMap (X Y : StateSpace) where
  map : X.S → Y.S
  mono : ∀ x y, X.le x y = true → Y.le (map x) (map y) = true

/-- A type of entities over a state space: the entities of a finite universe that
exist at each state. An entity that exists keeps existing along reachability, so
a type is a subobject of a constant copresheaf. -/
structure Entities (X : StateSpace) where
  U : Type
  [fin : Fintype U]
  [deq : DecidableEq U]
  ext : X.S → U → Bool
  mono : ∀ x y u, X.le x y = true → ext x u = true → ext y u = true

attribute [instance] Entities.fin Entities.deq

/-- The type of all the entities of `U`, at every state. -/
def Entities.const (X : StateSpace) (U : Type) [Fintype U] [DecidableEq U] : Entities X where
  U := U
  ext _ _ := true
  mono _ _ _ _ h := h

/-- Formulas over a state space: propositions, with quantifiers over types of
entities. `always p` holds at a state when `p` holds at every state reachable
from it. The quantifiers bind by functions: the body of `every E φ` is a formula
`φ u` for each entity `u`. -/
inductive Formula : StateSpace → Type 1 where
  | always {X : StateSpace} (p : X.S → Bool) : Formula X
  | top {X : StateSpace} : Formula X
  | bot {X : StateSpace} : Formula X
  | and {X : StateSpace} (φ ψ : Formula X) : Formula X
  | or {X : StateSpace} (φ ψ : Formula X) : Formula X
  | imp {X : StateSpace} (φ ψ : Formula X) : Formula X
  | pull {X Y : StateSpace} (f : StateMap X Y) (φ : Formula Y) : Formula X
  | ex {X Y : StateSpace} (f : StateMap X Y) (φ : Formula X) : Formula Y
  | all {X Y : StateSpace} (f : StateMap X Y) (φ : Formula X) : Formula Y
  | any {X : StateSpace} (E : Entities X) (φ : E.U → Formula X) : Formula X
  | every {X : StateSpace} (E : Entities X) (φ : E.U → Formula X) : Formula X

namespace Formula

/-- Negation: `φ` never holds from here on. -/
def not {X : StateSpace} (φ : Formula X) : Formula X := imp φ bot

/-- Forcing: whether a formula holds at a state. -/
def holds : {X : StateSpace} → Formula X → X.S → Bool
  | X, always p, x => decide (∀ y, X.le x y = true → p y = true)
  | _, top, _ => true
  | _, bot, _ => false
  | _, and φ ψ, x => φ.holds x && ψ.holds x
  | _, or φ ψ, x => φ.holds x || ψ.holds x
  | X, imp φ ψ, x => decide (∀ y, X.le x y = true → φ.holds y = true → ψ.holds y = true)
  | _, pull f φ, x => φ.holds (f.map x)
  | Y, ex f φ, y => decide (∃ x, Y.le (f.map x) y = true ∧ φ.holds x = true)
  | Y, all f φ, y => decide (∀ x, Y.le y (f.map x) = true → φ.holds x = true)
  | _, any E φ, x => decide (∃ u, E.ext x u = true ∧ (φ u).holds x = true)
  | X, every E φ, x =>
      decide (∀ y, X.le x y = true → ∀ u, E.ext y u = true → (φ u).holds y = true)

/-- Persistence: a formula that holds at a state holds at every state reachable
from it. -/
theorem holds_mono : ∀ {X : StateSpace} (φ : Formula X) {x y : X.S},
    X.le x y = true → φ.holds x = true → φ.holds y = true
  | X, always p, _, _, hxy, h => by
      simp only [holds, decide_eq_true_eq] at h ⊢
      exact fun z hz => h z (X.trans _ _ _ hxy hz)
  | _, top, _, _, _, _ => rfl
  | _, bot, _, _, _, h => h
  | _, and φ ψ, _, _, hxy, h => by
      simp only [holds, Bool.and_eq_true] at h ⊢
      exact ⟨φ.holds_mono hxy h.1, ψ.holds_mono hxy h.2⟩
  | _, or φ ψ, _, _, hxy, h => by
      simp only [holds, Bool.or_eq_true] at h ⊢
      exact h.imp (φ.holds_mono hxy) (ψ.holds_mono hxy)
  | X, imp φ ψ, _, _, hxy, h => by
      simp only [holds, decide_eq_true_eq] at h ⊢
      exact fun z hz => h z (X.trans _ _ _ hxy hz)
  | _, pull f φ, _, _, hxy, h => φ.holds_mono (f.mono _ _ hxy) h
  | Y, ex f φ, _, _, hxy, h => by
      simp only [holds, decide_eq_true_eq] at h ⊢
      obtain ⟨z, hz, hφ⟩ := h
      exact ⟨z, Y.trans _ _ _ hz hxy, hφ⟩
  | Y, all f φ, _, _, hxy, h => by
      simp only [holds, decide_eq_true_eq] at h ⊢
      exact fun z hz => h z (Y.trans _ _ _ hxy hz)
  | _, any E φ, _, _, hxy, h => by
      simp only [holds, decide_eq_true_eq] at h ⊢
      obtain ⟨u, hu, hφ⟩ := h
      exact ⟨u, E.mono _ _ _ hxy hu, (φ u).holds_mono hxy hφ⟩
  | X, every E φ, _, _, hxy, h => by
      simp only [holds, decide_eq_true_eq] at h ⊢
      exact fun z hz => h z (X.trans _ _ _ hxy hz)

/-- Double negation is recoverability: from every state reachable from `x`, a
state where `φ` holds is reachable. -/
theorem holds_not_not {X : StateSpace} (φ : Formula X) (x : X.S) :
    φ.not.not.holds x = true ↔
      ∀ y, X.le x y = true → ∃ z, X.le y z = true ∧ φ.holds z = true := by
  simp only [Formula.not, holds, decide_eq_true_eq, Bool.false_eq_true, imp_false, not_forall,
    not_not, exists_prop]

/-- `ex f` is left adjoint to `pull f`. -/
theorem ex_le_iff {X Y : StateSpace} (f : StateMap X Y) (φ : Formula X) (ψ : Formula Y) :
    (∀ y, (ex f φ).holds y = true → ψ.holds y = true) ↔
      ∀ x, φ.holds x = true → (pull f ψ).holds x = true := by
  constructor
  · intro h x hx
    apply h
    simp only [holds, decide_eq_true_eq]
    exact ⟨x, Y.refl _, hx⟩
  · intro h y hy
    simp only [holds, decide_eq_true_eq] at hy
    obtain ⟨x, hxy, hx⟩ := hy
    exact ψ.holds_mono hxy (h x hx)

/-- `all f` is right adjoint to `pull f`. -/
theorem le_all_iff {X Y : StateSpace} (f : StateMap X Y) (φ : Formula X) (ψ : Formula Y) :
    (∀ y, ψ.holds y = true → (all f φ).holds y = true) ↔
      ∀ x, (pull f ψ).holds x = true → φ.holds x = true := by
  constructor
  · intro h x hx
    have := h (f.map x) hx
    simp only [holds, decide_eq_true_eq] at this
    exact this x (Y.refl _)
  · intro h y hy
    simp only [holds, decide_eq_true_eq]
    exact fun x hx => h x (ψ.holds_mono hx hy)

end Formula

section Gluing

variable {A B P : StateSpace}

/-- Asynchronous gluing of an owner `A` and a consumer `B` along a published
language `P`: the consumer's view is at or behind the publication. -/
def comma (f : StateMap A P) (g : StateMap B P) : StateSpace where
  S := {q : A.S × B.S // P.le (g.map q.2) (f.map q.1) = true}
  le q r := A.le q.1.1 r.1.1 && B.le q.1.2 r.1.2
  refl q := by simp [A.refl, B.refl]
  trans q r s h₁ h₂ := by
    simp only [Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨A.trans _ _ _ h₁.1 h₂.1, B.trans _ _ _ h₁.2 h₂.2⟩

/-- Synchronous gluing: the consumer's view is the publication. -/
def pullback (f : StateMap A P) (g : StateMap B P) : StateSpace where
  S := {q : A.S × B.S // f.map q.1 = g.map q.2}
  le q r := A.le q.1.1 r.1.1 && B.le q.1.2 r.1.2
  refl q := by simp [A.refl, B.refl]
  trans q r s h₁ h₂ := by
    simp only [Bool.and_eq_true] at h₁ h₂ ⊢
    exact ⟨A.trans _ _ _ h₁.1 h₂.1, B.trans _ _ _ h₁.2 h₂.2⟩

theorem comma_le {f : StateMap A P} {g : StateMap B P} (q r : (comma f g).S) :
    (comma f g).le q r = (A.le q.1.1 r.1.1 && B.le q.1.2 r.1.2) := rfl

theorem pullback_le {f : StateMap A P} {g : StateMap B P} (q r : (pullback f g).S) :
    (pullback f g).le q r = (A.le q.1.1 r.1.1 && B.le q.1.2 r.1.2) := rfl

/-- The owner's part of an asynchronous state. -/
def comma.fst (f : StateMap A P) (g : StateMap B P) : StateMap (comma f g) A where
  map q := q.1.1
  mono q r h := by
    rw [comma_le, Bool.and_eq_true] at h
    exact h.1

/-- The consumer's part of an asynchronous state. -/
def comma.snd (f : StateMap A P) (g : StateMap B P) : StateMap (comma f g) B where
  map q := q.1.2
  mono q r h := by
    rw [comma_le, Bool.and_eq_true] at h
    exact h.2

/-- The owner's part of a synchronous state. -/
def pullback.fst (f : StateMap A P) (g : StateMap B P) : StateMap (pullback f g) A where
  map q := q.1.1
  mono q r h := by
    rw [pullback_le, Bool.and_eq_true] at h
    exact h.1

/-- The consumer's part of a synchronous state. -/
def pullback.snd (f : StateMap A P) (g : StateMap B P) : StateMap (pullback f g) B where
  map q := q.1.2
  mono q r h := by
    rw [pullback_le, Bool.and_eq_true] at h
    exact h.2

/-- A synchronous state is an asynchronous one. -/
def pullback.toComma (f : StateMap A P) (g : StateMap B P) :
    StateMap (pullback f g) (comma f g) where
  map q := ⟨q.1, by rw [q.2]; exact P.refl _⟩
  mono _ _ h := h

/-- Whether the consumer's view of an asynchronous state is the publication. -/
def comma.consistent (f : StateMap A P) (g : StateMap B P) (q : (comma f g).S) : Bool :=
  decide (f.map q.1.1 = g.map q.1.2)

/-- The consistent asynchronous states are the synchronous ones. -/
theorem comma.consistent_iff (f : StateMap A P) (g : StateMap B P) (q : (comma f g).S) :
    comma.consistent f g q = true ↔ ∃ p, (pullback.toComma f g).map p = q := by
  simp only [comma.consistent, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨⟨q.1, h⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact p.2

/-- The consumer follows the published language: from each state, every move of
the publication from its view is the view of a move of the consumer. -/
def Follows (g : StateMap B P) : Prop :=
  ∀ b q, P.le (g.map b) q = true → ∃ b', B.le b b' = true ∧ g.map b' = q

instance (g : StateMap B P) : Decidable (Follows g) := by
  unfold Follows
  infer_instance

/-- The owner explains the publication: every publication before the current
one is the publication of an earlier state of the owner. -/
def Explains (f : StateMap A P) : Prop :=
  ∀ a q, P.le q (f.map a) = true → ∃ a', A.le a' a = true ∧ f.map a' = q

instance (f : StateMap A P) : Decidable (Explains f) := by
  unfold Explains
  infer_instance

/-- A consumer that follows can always catch up: from every asynchronous state,
a consistent one is reachable, by moves of the consumer alone. -/
theorem comma_restorable (f : StateMap A P) {g : StateMap B P} (hg : Follows g)
    (q : (comma f g).S) :
    ∃ r, (comma f g).le q r = true ∧ comma.consistent f g r = true ∧ r.1.1 = q.1.1 := by
  obtain ⟨b, hb, hv⟩ := hg q.1.2 (f.map q.1.1) q.2
  refine ⟨⟨(q.1.1, b), by rw [hv]; exact P.refl _⟩, ?_, ?_, rfl⟩
  · rw [comma_le, A.refl, hb]
    rfl
  · simp only [comma.consistent, decide_eq_true_eq]
    exact hv.symm

/-- The asynchronous system leaves the owner free: every move of the owner is a
move of the system, with the consumer standing still. -/
theorem comma_fst_follows (f : StateMap A P) (g : StateMap B P) :
    Follows (comma.fst f g) := by
  intro q a ha
  have ha' : A.le q.1.1 a = true := ha
  refine ⟨⟨(a, q.1.2), P.trans _ _ _ q.2 (f.mono _ _ ha')⟩, ?_, rfl⟩
  change (A.le q.1.1 a && B.le q.1.2 q.1.2) = true
  rw [ha', B.refl]
  rfl

/-- With a consumer that follows, the synchronous system leaves the owner free:
every move of the owner is a move of the system. -/
theorem pullback_fst_follows (f : StateMap A P) {g : StateMap B P} (hg : Follows g) :
    Follows (pullback.fst f g) := by
  intro q a ha
  have ha' : A.le q.1.1 a = true := ha
  have hq : P.le (g.map q.1.2) (f.map a) = true := by
    rw [← q.2]
    exact f.mono _ _ ha'
  obtain ⟨b, hb, hv⟩ := hg q.1.2 (f.map a) hq
  refine ⟨⟨(a, b), hv.symm⟩, ?_, rfl⟩
  change (A.le q.1.1 a && B.le q.1.2 b) = true
  rw [ha', hb]
  rfl

/-- A condition that holds from `f x` on holds at the image of every state
reachable from `x`. -/
theorem Formula.pull_always_le {X Y : StateSpace} (f : StateMap X Y) (p : Y.S → Bool)
    (x : X.S) (h : (Formula.pull f (Formula.always p)).holds x = true) :
    (Formula.always fun x' => p (f.map x')).holds x = true := by
  simp only [Formula.holds, decide_eq_true_eq] at h ⊢
  exact fun x' hx => h _ (f.mono _ _ hx)

/-- Along a map that follows, the converse holds too: a condition on `Y` says
the same from `f x` on as along the moves from `x`. Along a part of a system
that does not follow, the system reaches fewer states than the part alone. -/
theorem Formula.pull_always {X Y : StateSpace} {f : StateMap X Y} (hf : Follows f)
    (p : Y.S → Bool) (x : X.S) :
    (Formula.pull f (Formula.always p)).holds x =
      (Formula.always fun x' => p (f.map x')).holds x := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨Formula.pull_always_le f p x, fun h => ?_⟩
  simp only [Formula.holds, decide_eq_true_eq] at h ⊢
  intro y hy
  obtain ⟨x', hx, rfl⟩ := hf x y hy
  exact h x' hx

/-- The asynchronous system settles: from every reachable state, a state is
reachable from which the view stays equal to the publication. -/
def comma.settles (f : StateMap A P) (g : StateMap B P) : Formula (comma f g) :=
  (Formula.always (comma.consistent f g)).not.not

/-- Beck–Chevalley for the asynchronous gluing: the owner states above a system
state whose consumer part satisfies `φ` are those whose publication is at or
after the view of a consumer state that satisfies `φ`. -/
theorem comma_beckChevalley (f : StateMap A P) (g : StateMap B P) (φ : Formula B) (a : A.S) :
    (Formula.ex (comma.fst f g) (Formula.pull (comma.snd f g) φ)).holds a =
      (Formula.pull f (Formula.ex g φ)).holds a := by
  simp only [Formula.holds, decide_eq_decide]
  constructor
  · rintro ⟨q, hq, hφ⟩
    exact ⟨q.1.2, P.trans _ _ _ q.2 (f.mono _ _ hq), hφ⟩
  · rintro ⟨b, hb, hφ⟩
    exact ⟨⟨(a, b), hb⟩, A.refl a, hφ⟩

/-- The direction of Beck–Chevalley that holds for every synchronous gluing. -/
theorem pullback_beckChevalley_le (f : StateMap A P) (g : StateMap B P) (φ : Formula B)
    (a : A.S)
    (h : (Formula.ex (pullback.fst f g) (Formula.pull (pullback.snd f g) φ)).holds a = true) :
    (Formula.pull f (Formula.ex g φ)).holds a = true := by
  simp only [Formula.holds, decide_eq_true_eq] at h ⊢
  obtain ⟨q, hq, hφ⟩ := h
  refine ⟨q.1.2, ?_, hφ⟩
  rw [← q.2]
  exact f.mono _ _ hq

/-- Beck–Chevalley for the synchronous gluing, when the consumer follows. -/
theorem pullback_beckChevalley_of_follows (f : StateMap A P) {g : StateMap B P}
    (hg : Follows g) (φ : Formula B) (a : A.S) :
    (Formula.ex (pullback.fst f g) (Formula.pull (pullback.snd f g) φ)).holds a =
      (Formula.pull f (Formula.ex g φ)).holds a := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨pullback_beckChevalley_le f g φ a, fun h => ?_⟩
  simp only [Formula.holds, decide_eq_true_eq] at h ⊢
  obtain ⟨b, hb, hφ⟩ := h
  obtain ⟨b', hbb, hv⟩ := hg b (f.map a) hb
  exact ⟨⟨(a, b'), hv.symm⟩, A.refl a, φ.holds_mono hbb hφ⟩

/-- Beck–Chevalley for the synchronous gluing, when the owner explains the
publication. -/
theorem pullback_beckChevalley_of_explains {f : StateMap A P} (hf : Explains f)
    (g : StateMap B P) (φ : Formula B) (a : A.S) :
    (Formula.ex (pullback.fst f g) (Formula.pull (pullback.snd f g) φ)).holds a =
      (Formula.pull f (Formula.ex g φ)).holds a := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨pullback_beckChevalley_le f g φ a, fun h => ?_⟩
  simp only [Formula.holds, decide_eq_true_eq] at h ⊢
  obtain ⟨b, hb, hφ⟩ := h
  obtain ⟨a', ha, hv⟩ := hf a (g.map b) hb
  exact ⟨⟨(a', b), hv⟩, ha, hφ⟩

end Gluing

section Families

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A family of independent aggregates: a state gives a state of `X` to each
member, and the family reaches what its members reach, each on its own. -/
def StateSpace.pi (I : Type) [Fintype I] [DecidableEq I] (X : StateSpace) : StateSpace where
  S := I → X.S
  le s t := decide (∀ i, X.le (s i) (t i) = true)
  refl s := by simp [X.refl]
  trans s t u h₁ h₂ := by
    simp only [decide_eq_true_eq] at h₁ h₂ ⊢
    exact fun i => X.trans _ _ _ (h₁ i) (h₂ i)

theorem StateSpace.pi_le {X : StateSpace} (s t : (StateSpace.pi I X).S) :
    (StateSpace.pi I X).le s t = true ↔ ∀ i, X.le (s i) (t i) = true :=
  decide_eq_true_iff

/-- The member `i` of a family. -/
def StateSpace.pi.proj (X : StateSpace) (i : I) : StateMap (StateSpace.pi I X) X where
  map s := s i
  mono s t h := (StateSpace.pi_le s t).mp h i

/-- Moving one member, the others standing still. -/
theorem StateSpace.pi.le_update {X : StateSpace} (s : (StateSpace.pi I X).S) (i : I) (x : X.S)
    (hx : X.le (s i) x = true) :
    (StateSpace.pi I X).le s (Function.update s i x) = true := by
  rw [StateSpace.pi_le]
  intro j
  rw [Function.update_apply]
  split_ifs with h
  · subst h
    exact hx
  · exact X.refl _

/-- A member moves alone: the projections of a family follow. -/
theorem StateSpace.pi.proj_follows (X : StateSpace) (i : I) :
    Follows (StateSpace.pi.proj X i) := by
  intro s x hx
  exact ⟨Function.update s i x, StateSpace.pi.le_update s i x hx, by
    simp [StateSpace.pi.proj]⟩

/-- The members of a family, all present at every state. -/
def StateSpace.pi.members (X : StateSpace) : Entities (StateSpace.pi I X) :=
  Entities.const _ I

/-- The members of a family whose state satisfies `p`, a condition that
persists: the aggregates that exist, when `p` says that an aggregate has been
created. -/
def StateSpace.pi.alive (X : StateSpace) (p : X.S → Bool)
    (hp : ∀ x y, X.le x y = true → p x = true → p y = true) :
    Entities (StateSpace.pi I X) where
  U := I
  ext s i := p (s i)
  mono s t i h := hp _ _ ((StateSpace.pi_le s t).mp h i)

namespace Formula

/-- Two formulas that hold at the same states have double negations that hold at
the same states. -/
theorem holds_not_not_congr {X : StateSpace} {φ ψ : Formula X}
    (h : ∀ x, φ.holds x = ψ.holds x) (x : X.S) :
    φ.not.not.holds x = ψ.not.not.holds x := by
  simp only [Formula.not, holds, h]

/-- A formula holds of every member of a family exactly when it holds of each
member's state. -/
theorem holds_every_members {X : StateSpace} (ψ : Formula X) (s : (StateSpace.pi I X).S) :
    (every (StateSpace.pi.members X) fun i => pull (StateSpace.pi.proj X i) ψ).holds s =
      true ↔ ∀ i, ψ.holds (s i) = true := by
  simp only [holds, StateSpace.pi.members, Entities.const, StateSpace.pi.proj,
    decide_eq_true_eq, forall_const]
  constructor
  · intro h i
    exact h s ((StateSpace.pi I X).refl s) i
  · intro h y hy i
    exact ψ.holds_mono ((StateSpace.pi_le s y).mp hy i) (h i)

/-- A formula holds of every member that exists, now or later, exactly when it
holds of each member from the state on where it exists. -/
theorem holds_every_alive {X : StateSpace} (p : X.S → Bool)
    (hp : ∀ x y, X.le x y = true → p x = true → p y = true) (ψ : Formula X)
    (s : (StateSpace.pi I X).S) :
    (every (StateSpace.pi.alive X p hp) fun i => pull (StateSpace.pi.proj X i) ψ).holds s =
      true ↔ ∀ i, (imp (always p) ψ).holds (s i) = true := by
  simp only [holds, StateSpace.pi.alive, StateSpace.pi.proj, decide_eq_true_eq]
  constructor
  · intro h i x hx hpx
    have := h (Function.update s i x) (StateSpace.pi.le_update s i x hx) i
    simp only [Function.update_self] at this
    exact this (hpx x (X.refl x))
  · intro h y hy i hpy
    exact h i (y i) ((StateSpace.pi_le s y).mp hy i) (fun z hz => hp _ _ hz hpy)

/-- Recoverability of a family is recoverability of each member: from every
state the family reaches, a state where every member satisfies `ψ` is reachable,
exactly when this holds of each member alone. -/
theorem holds_not_not_every_members {X : StateSpace} (ψ : Formula X)
    (s : (StateSpace.pi I X).S) :
    (every (StateSpace.pi.members X) fun i => pull (StateSpace.pi.proj X i) ψ).not.not.holds s =
      true ↔ ∀ i, ψ.not.not.holds (s i) = true := by
  simp only [holds_not_not, holds_every_members]
  constructor
  · intro h i x hx
    obtain ⟨z, hz, hψ⟩ := h (Function.update s i x) (StateSpace.pi.le_update s i x hx)
    refine ⟨z i, ?_, hψ i⟩
    have := (StateSpace.pi_le _ z).mp hz i
    simpa using this
  · intro h y hy
    have hy' := (StateSpace.pi_le s y).mp hy
    choose z hz hψ using fun i => h i (y i) (hy' i)
    exact ⟨z, (StateSpace.pi_le y z).mpr hz, hψ⟩

/-- The same for the members that exist, now or later. -/
theorem holds_not_not_every_alive {X : StateSpace} (p : X.S → Bool)
    (hp : ∀ x y, X.le x y = true → p x = true → p y = true) (ψ : Formula X)
    (s : (StateSpace.pi I X).S) :
    (every (StateSpace.pi.alive X p hp) fun i => pull (StateSpace.pi.proj X i) ψ).not.not.holds
      s = true ↔ ∀ i, (imp (always p) ψ).not.not.holds (s i) = true := by
  rw [holds_not_not_congr (ψ := every (StateSpace.pi.members X) fun i =>
      pull (StateSpace.pi.proj X i) (imp (always p) ψ)), holds_not_not_every_members]
  intro t
  apply Bool.eq_iff_iff.mpr
  rw [holds_every_alive, holds_every_members]

end Formula

/-- The states of `X` that satisfy a rule, with the order of `X`. A rule across
the members of a family narrows the family to such a subspace. -/
def StateSpace.sub (X : StateSpace) (p : X.S → Bool) : StateSpace where
  S := {x : X.S // p x = true}
  le x y := X.le x.1 y.1
  refl x := X.refl x.1
  trans x y z := X.trans x.1 y.1 z.1

/-- The inclusion of the states that satisfy a rule. -/
def StateSpace.sub.incl (X : StateSpace) (p : X.S → Bool) : StateMap (X.sub p) X where
  map x := x.1
  mono _ _ h := h

end Families

end DDD
