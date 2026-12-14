import DDD.Behaviour
import DDD.EventType

/-!
# Lifecycles: abstract state spaces read from the states of a schema

The state spaces of `Behaviour.lean` given by a schema. A lifecycle of a root of
a schema has finite stages, preordered by reachability, and reads the stage of
each entity of the root from a finite state of the schema. The stages and their
order are declared; the data gives the current stage.

- `presence`: an entity is absent, then present. `Lifecycle.byPresence e` reads
  whether the entity `i` of `e` exists.
- `Lifecycle.Reads n X`: the entity `i` is at the stage `absent` exactly when `X`
  has no entity `i` of the root, for the first `n` entities; decidable, and true
  of every state for `byPresence` (`byPresence_reads`).
- `Lifecycle.state n X`: the stages of the first `n` entities, a state of the
  family of `Behaviour.lean`, whose members are the entities of the root.
- `Lifecycle.present`: the presence of an entity at a stage.

Along a translation `T : P → S` that sends an entity type `e` of `P` to the root
of a lifecycle of `S`, reading presence commutes with restriction: the presence
of the entity `i` of `e` in the view of `X` is the presence at the stage of `i`
in `X` (`present_view`). So a published language read by presence is the image
of its owner's lifecycle, and of a consumer's, along the two translations.

Two states that agree on the published language give a synchronous state of the
lifecycles of the owner and the consumer (`present_eq_of_agree`); a consumer whose
view has no more entities of `e` than the publication gives an asynchronous one
(`present_le_of_size_le`). `asyncState` and `syncState` build the states of the
families of the two gluings.

An event type of the published language with a reference to `e` has occurrences
that name entities of `e`: a checked occurrence names a present entity
(`occurrence_present`). The occurrences emitted so far are abstracted by the
entities they name: `occurrences` is the type of entities of a family of
gluings whose owner part is present.
-/

namespace DDD

/-- Presence: an entity is absent (`false`), then present (`true`). -/
def presence : StateSpace where
  S := Bool
  le a b := !a || b
  refl := by decide
  trans := by decide

/-- The lifecycle of the entities of a root of a schema: its stages, the stage
`absent` of an entity that does not exist, below every stage and above none, and
how to read the stage of the entity numbered `i` in a finite state. -/
structure Lifecycle where
  stages : StateSpace
  root : String
  absent : stages.S
  absent_le : ∀ x, stages.le absent x = true
  only_absent : ∀ x, stages.le x absent = true → x = absent
  read : FinState LitK → ℕ → stages.S

namespace Lifecycle

variable (lc : Lifecycle)

/-- The lifecycle reads `X` on its first `n` entities: the entity `i` is at the
stage `absent` exactly when `X` has no entity `i` of the root. -/
def Reads (n : ℕ) (X : FinState LitK) : Prop :=
  ∀ i : Fin n, lc.read X i = lc.absent ↔ X.size lc.root ≤ i

instance (n : ℕ) (X : FinState LitK) : Decidable (lc.Reads n X) := by
  unfold Reads
  infer_instance

/-- The stages of the first `n` entities of the root in `X`. -/
def state (n : ℕ) (X : FinState LitK) : (StateSpace.pi (Fin n) lc.stages).S :=
  fun i => lc.read X i

/-- Whether an entity at a stage is present. -/
def present : StateMap lc.stages presence where
  map x := decide (x ≠ lc.absent)
  mono x y h := by
    by_cases hx : x = lc.absent
    · simp [presence, hx]
    · have hy : y ≠ lc.absent := fun hy => hx (lc.only_absent x (hy ▸ h))
      simp [presence, hx, hy]

/-- The lifecycle of presence alone. -/
def byPresence (root : String) : Lifecycle where
  stages := presence
  root := root
  absent := false
  absent_le := by decide
  only_absent := by decide
  read X i := decide (i < X.size root)

theorem byPresence_reads (root : String) (n : ℕ) (X : FinState LitK) :
    (byPresence root).Reads n X := by
  intro i
  change decide (↑i < X.size root) = false ↔ X.size root ≤ ↑i
  rw [decide_eq_false_iff_not, not_lt]

variable {lc}

/-- Reading presence commutes with restriction: along a translation that sends
`e` to the root, the presence of the entity `i` of `e` in the view of `X` is the
presence at the stage of `i` in `X`. -/
theorem present_view (L : TypeList) (T : Translation) {P S : Schema} {e : String}
    (he : e ∈ P.entities) (hT : T.ent e = lc.root) {n : ℕ} {X : FinState LitK}
    (hX : lc.Reads n X) (i : Fin n) :
    (byPresence e).read (X.vrestrictLit L T P S) i = lc.present.map (lc.read X i) := by
  simp only [byPresence, present, FinState.size_vrestrictLit he, hT]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, ne_eq, hX i, not_le]

/-- Two states that agree on the published language have the same presence on
it: the owner's and the consumer's lifecycles glue synchronously. -/
theorem present_eq_of_agree {lo lc : Lifecycle} (L : TypeList) (T T' : Translation)
    {P S S' : Schema} {e : String} (he : e ∈ P.entities) (hT : T.ent e = lo.root)
    (hT' : T'.ent e = lc.root) {n : ℕ} {X Y : FinState LitK} (hX : lo.Reads n X)
    (hY : lc.Reads n Y) (h : X.vrestrictLit L T P S = Y.vrestrictLit L T' P S') (i : Fin n) :
    lo.present.map (lo.read X i) = lc.present.map (lc.read Y i) := by
  rw [← present_view (S := S) L T he hT hX, ← present_view (S := S') L T' he hT' hY, h]

/-- A consumer whose view has no more entities of `e` than the publication is
behind it: the two lifecycles glue asynchronously. -/
theorem present_le_of_size_le {lo lc : Lifecycle} (L : TypeList) (T T' : Translation)
    {P S S' : Schema} {e : String} (he : e ∈ P.entities) (hT : T.ent e = lo.root)
    (hT' : T'.ent e = lc.root) {n : ℕ} {X Y : FinState LitK} (hX : lo.Reads n X)
    (hY : lc.Reads n Y)
    (h : (Y.vrestrictLit L T' P S').size e ≤ (X.vrestrictLit L T P S).size e) (i : Fin n) :
    presence.le (lc.present.map (lc.read Y i)) (lo.present.map (lo.read X i)) = true := by
  rw [← present_view (S := S) L T he hT hX, ← present_view (S := S') L T' he hT' hY]
  simp only [presence, byPresence, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, decide_eq_true_eq]
  omega

/-- A checked occurrence of an event type with a reference `r` to `e` names a
present entity of the root, along a translation that sends `e` to the root. -/
theorem occurrence_present {L : TypeList} {T : Translation} {P S : Schema} {ev : EventType}
    {occ : Occurrence LitK} {X : FinState LitK} {e r : String} {n : ℕ}
    (hev : ev.check P = true) (h : occ.checkAt L T P S ev X = true) (hr : (r, e) ∈ ev.refs)
    (hT : T.ent e = lc.root) (hX : lc.Reads n X) {i : Fin n}
    (hi : occ.refs.lookup r = some i) :
    lc.present.map (lc.read X i) = true := by
  obtain ⟨j, hj, hlt⟩ := Occurrence.resolvesAt hev h hr
  rw [hi] at hj
  cases hj
  change decide (lc.read X i ≠ lc.absent) = true
  apply decide_eq_true
  rw [ne_eq, hX i, not_le, ← hT]
  exact hlt

end Lifecycle

section Families

variable {n : ℕ}

/-- The state of the family of asynchronous gluings of the owner's and the
consumer's lifecycles, from a state `X` of the owner and a state `Y` of the
consumer that is behind it. -/
def asyncState (lo lc : Lifecycle) (n : ℕ) (X Y : FinState LitK)
    (h : ∀ i : Fin n,
      presence.le (lc.present.map (lc.read Y i)) (lo.present.map (lo.read X i)) = true) :
    (StateSpace.pi (Fin n) (comma lo.present lc.present)).S :=
  fun i => ⟨(lo.read X i, lc.read Y i), h i⟩

/-- The state of the family of synchronous gluings, from two states that agree. -/
def syncState (lo lc : Lifecycle) (n : ℕ) (X Y : FinState LitK)
    (h : ∀ i : Fin n, lo.present.map (lo.read X i) = lc.present.map (lc.read Y i)) :
    (StateSpace.pi (Fin n) (pullback lo.present lc.present)).S :=
  fun i => ⟨(lo.read X i, lc.read Y i), h i⟩

/-- The owner part is present: a condition that persists. -/
theorem present_fst_mono {A B : StateSpace} (f : StateMap A presence) (g : StateMap B presence)
    (q r : (comma f g).S) (h : (comma f g).le q r = true) (hq : f.map q.1.1 = true) :
    f.map r.1.1 = true := by
  have := f.mono q.1.1 r.1.1 ((comma.fst f g).mono q r h)
  change (!f.map q.1.1 || f.map r.1.1) = true at this
  rw [hq] at this
  simpa using this

theorem present_fst_mono_pullback {A B : StateSpace} (f : StateMap A presence)
    (g : StateMap B presence) (q r : (pullback f g).S) (h : (pullback f g).le q r = true)
    (hq : f.map q.1.1 = true) : f.map r.1.1 = true := by
  have := f.mono q.1.1 r.1.1 ((pullback.fst f g).mono q r h)
  change (!f.map q.1.1 || f.map r.1.1) = true at this
  rw [hq] at this
  simpa using this

/-- The occurrences emitted so far of an event type that names the root, in the
family of asynchronous gluings: one for each entity that the owner has
published. -/
def occurrences {A B : StateSpace} (f : StateMap A presence) (g : StateMap B presence)
    (n : ℕ) : Entities (StateSpace.pi (Fin n) (comma f g)) :=
  StateSpace.pi.alive _ (fun q => f.map q.1.1) (present_fst_mono f g)

/-- The same in the family of synchronous gluings. -/
def occurrencesSync {A B : StateSpace} (f : StateMap A presence) (g : StateMap B presence)
    (n : ℕ) : Entities (StateSpace.pi (Fin n) (pullback f g)) :=
  StateSpace.pi.alive _ (fun q => f.map q.1.1) (present_fst_mono_pullback f g)

end Families

end DDD
