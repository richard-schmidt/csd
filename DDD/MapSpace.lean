import DDD.Runs
import Mathlib.Data.Fintype.Option

/-!
# The states of a whole map

The gluings of `Behaviour.lean` join an owner and one consumer of a published
language. A map has several: a published language read by several consumers, and
consumers that publish in turn. `MapDiagram` is such a diagram: parts, each a
state space, and arrows, each with an owner part, a consumer part, the published
stages, the owner's map and the consumer's map to them, and whether it glues
asynchronously.

- `MapDiagram.space`: the families of states, one per part, whose view along each
  arrow is at or behind the publication when the arrow glues asynchronously, and
  equal to it otherwise. It is the limit of the diagram, lax along the
  asynchronous arrows: the projections form a cone (`MapDiagram.cone`), and every
  cone factors through it in exactly one way (`lift`, `proj_lift`,
  `lift_unique`).
- `toComma` and `toPullback`: the restriction to one arrow, a state of the gluing
  of `Behaviour.lean`. A diagram of one arrow has the space of that gluing: the
  restrictions of `pair` have inverses (`pair.ofComma`, `pair.ofPullback`).
- `MapDiagram.step`: the steps of the whole map. The parts are sorted into
  groups, those glued synchronously to each other; a step moves the parts of one
  group, each by a step or not at all, and at least one by a step, while the
  others stand still. A diagram of one arrow has the steps of `comma.step` with a
  group per part (`pair.step_comma`), and those of `pullback.step` with one group
  (`pair.step_pullback`).

A formula of a part or of an arrow is read on the whole map along the projection
or the restriction (`Formula.along`): its conditions are read on the part, and
`always` and implication range over the states of the whole map. Along a map that
follows, it says the same as on the part (`Formula.holds_along`). Along one that
does not, safety still carries over (`Formula.pull_always_le`), and the whole map
can narrow what the part reaches.

A published language with its owner and consumers indexed by `I` is a diagram
(`star`). The owner and one consumer can move as they do in their own gluing, the
other consumers following them (`star.extend`), when every other consumer glued
synchronously follows the published language. Then the restriction to that
consumer follows (`star.toComma_follows`, `star.toPullback_follows`), and so does
the owner part when every synchronous consumer follows (`star.owner_follows`):
consumers glued asynchronously never narrow each other, nor the owner.
-/

namespace DDD

/-- A diagram of gluings: parts indexed by `C`, each a state space, and arrows
indexed by `E`, each from the owner of a published language to one of its
consumers, with the published stages, the owner's map and the consumer's map to
them, and whether the consumer glues asynchronously. -/
structure MapDiagram where
  C : Type
  [finC : Fintype C]
  [deqC : DecidableEq C]
  X : C → StateSpace
  E : Type
  [finE : Fintype E]
  [deqE : DecidableEq E]
  P : E → StateSpace
  owner : E → C
  consumer : E → C
  f : ∀ e, StateMap (X (owner e)) (P e)
  g : ∀ e, StateMap (X (consumer e)) (P e)
  async : E → Bool

attribute [instance] MapDiagram.finC MapDiagram.deqC MapDiagram.finE MapDiagram.deqE

namespace MapDiagram

variable (D : MapDiagram)

/-- A family of states, one per part, satisfies the arrow `e`: the view of its
consumer is at or behind the publication of its owner, or equal to it when the
arrow glues synchronously. -/
def agrees (x : ∀ c, (D.X c).S) (e : D.E) : Bool :=
  if D.async e then (D.P e).le ((D.g e).map (x (D.consumer e))) ((D.f e).map (x (D.owner e)))
  else decide ((D.f e).map (x (D.owner e)) = (D.g e).map (x (D.consumer e)))

/-- The states of the whole map: the families of states of the parts that satisfy
every arrow, ordered part by part. -/
def space : StateSpace where
  S := {x : ∀ c, (D.X c).S // ∀ e, D.agrees x e = true}
  le x y := decide (∀ c, (D.X c).le (x.1 c) (y.1 c) = true)
  refl x := decide_eq_true fun c => (D.X c).refl _
  trans x y z h₁ h₂ := by
    simp only [decide_eq_true_eq] at h₁ h₂ ⊢
    exact fun c => (D.X c).trans _ _ _ (h₁ c) (h₂ c)

theorem space_le (x y : D.space.S) :
    D.space.le x y = true ↔ ∀ c, (D.X c).le (x.1 c) (y.1 c) = true :=
  decide_eq_true_iff

/-- The part `c` of a state of the whole map. -/
def proj (c : D.C) : StateMap D.space (D.X c) where
  map x := x.1 c
  mono x y h := (D.space_le x y).mp h c

/-- A cone over the diagram: a state space with a map to each part, such that the
images of each state satisfy every arrow. -/
structure Cone (Z : StateSpace) where
  leg : ∀ c, StateMap Z (D.X c)
  agrees : ∀ z e, D.agrees (fun c => (leg c).map z) e = true

/-- The projections form a cone. -/
def cone : D.Cone D.space where
  leg := D.proj
  agrees x := x.2

/-- The map through which a cone factors. -/
def lift {Z : StateSpace} (K : D.Cone Z) : StateMap Z D.space where
  map z := ⟨fun c => (K.leg c).map z, K.agrees z⟩
  mono _ _ h := (D.space_le _ _).mpr fun c => (K.leg c).mono _ _ h

theorem proj_lift {Z : StateSpace} (K : D.Cone Z) (c : D.C) (z : Z.S) :
    (D.proj c).map ((D.lift K).map z) = (K.leg c).map z := rfl

/-- The factorisation is unique: a map whose composites with the projections are
the legs of the cone is `lift`. -/
theorem lift_unique {Z : StateSpace} (K : D.Cone Z) (h : StateMap Z D.space)
    (hh : ∀ c z, (D.proj c).map (h.map z) = (K.leg c).map z) (z : Z.S) :
    h.map z = (D.lift K).map z :=
  Subtype.ext (funext fun c => hh c z)

/-- The restriction of a state of the whole map to an arrow that glues
asynchronously: a state of the comma. -/
def toComma (e : D.E) (h : D.async e = true) : StateMap D.space (comma (D.f e) (D.g e)) where
  map x := ⟨(x.1 (D.owner e), x.1 (D.consumer e)), by
    have := x.2 e
    simpa only [agrees, h, if_true] using this⟩
  mono x y hxy := by
    rw [comma_le, Bool.and_eq_true]
    exact ⟨(D.space_le x y).mp hxy _, (D.space_le x y).mp hxy _⟩

/-- The restriction of a state of the whole map to an arrow that glues
synchronously: a state of the pullback. -/
def toPullback (e : D.E) (h : D.async e = false) :
    StateMap D.space (pullback (D.f e) (D.g e)) where
  map x := ⟨(x.1 (D.owner e), x.1 (D.consumer e)), by
    have := x.2 e
    simpa only [agrees, h, Bool.false_eq_true, if_false, decide_eq_true_eq] using this⟩
  mono x y hxy := by
    rw [pullback_le, Bool.and_eq_true]
    exact ⟨(D.space_le x y).mp hxy _, (D.space_le x y).mp hxy _⟩

/-- The steps of the whole map: the parts of one group, those with the same
`group`, each take a step of `stepX` or stand still, at least one takes a step,
and the parts of the other groups stand still. -/
def step (group : D.C → D.C) (stepX : ∀ c, (D.X c).S → (D.X c).S → Bool)
    (x y : D.space.S) : Bool :=
  decide (∃ k, (∀ c, group c ≠ k → x.1 c = y.1 c) ∧
    (∀ c, group c = k → stepX c (x.1 c) (y.1 c) = true ∨ x.1 c = y.1 c) ∧
    ∃ c, group c = k ∧ stepX c (x.1 c) (y.1 c) = true)

theorem step_le {group : D.C → D.C} {stepX : ∀ c, (D.X c).S → (D.X c).S → Bool}
    (h : ∀ c x y, stepX c x y = true → (D.X c).le x y = true) (x y : D.space.S)
    (hs : D.step group stepX x y = true) : D.space.le x y = true := by
  simp only [step, decide_eq_true_eq] at hs
  obtain ⟨k, h₁, h₂, -⟩ := hs
  refine (D.space_le x y).mpr fun c => ?_
  by_cases hc : group c = k
  · rcases h₂ c hc with h' | h'
    · exact h c _ _ h'
    · rw [h']
      exact (D.X c).refl _
  · rw [h₁ c hc]
    exact (D.X c).refl _

end MapDiagram

/-! ## A diagram of one arrow -/

section Pair

variable {A B P : StateSpace}

/-- The diagram of one arrow: the owner `A`, the part `true`, and the consumer
`B`, the part `false`, of the published language `P`. -/
def MapDiagram.pair (f : StateMap A P) (g : StateMap B P) (async : Bool) : MapDiagram where
  C := Bool
  X c := match c with
    | true => A
    | false => B
  E := Unit
  P _ := P
  owner _ := true
  consumer _ := false
  f _ := f
  g _ := g
  async _ := async

namespace MapDiagram.pair

variable (f : StateMap A P) (g : StateMap B P)

/-- A state of the comma as a state of the diagram of one asynchronous arrow. -/
def ofComma : StateMap (comma f g) (pair f g true).space where
  map q := ⟨fun c => match c with
    | true => q.1.1
    | false => q.1.2, fun _ => q.2⟩
  mono q r h := by
    rw [comma_le, Bool.and_eq_true] at h
    refine ((pair f g true).space_le _ _).mpr fun c => ?_
    cases c
    · exact h.2
    · exact h.1

/-- A state of the pullback as a state of the diagram of one synchronous arrow. -/
def ofPullback : StateMap (pullback f g) (pair f g false).space where
  map q := ⟨fun c => match c with
    | true => q.1.1
    | false => q.1.2, fun _ => decide_eq_true q.2⟩
  mono q r h := by
    rw [pullback_le, Bool.and_eq_true] at h
    refine ((pair f g false).space_le _ _).mpr fun c => ?_
    cases c
    · exact h.2
    · exact h.1

theorem toComma_ofComma (q : (comma f g).S) :
    ((pair f g true).toComma () rfl).map ((ofComma f g).map q) = q := rfl

theorem ofComma_toComma (x : (pair f g true).space.S) :
    (ofComma f g).map (((pair f g true).toComma () rfl).map x) = x := by
  apply Subtype.ext
  funext c
  cases c <;> rfl

theorem toPullback_ofPullback (q : (pullback f g).S) :
    ((pair f g false).toPullback () rfl).map ((ofPullback f g).map q) = q := rfl

theorem ofPullback_toPullback (x : (pair f g false).space.S) :
    (ofPullback f g).map (((pair f g false).toPullback () rfl).map x) = x := by
  apply Subtype.ext
  funext c
  cases c <;> rfl

variable (stepA : A.S → A.S → Bool) (stepB : B.S → B.S → Bool)

/-- The steps of the parts of a diagram of one arrow. -/
def steps (async : Bool) : ∀ c, ((pair f g async).X c).S → ((pair f g async).X c).S → Bool
  | true => stepA
  | false => stepB

/-- With a group for each part, the steps of a diagram of one asynchronous arrow
are those of the comma. -/
theorem step_comma (x y : (pair f g true).space.S) :
    (pair f g true).step id (steps f g stepA stepB true) x y =
      comma.step f g stepA stepB (((pair f g true).toComma () rfl).map x)
        (((pair f g true).toComma () rfl).map y) := by
  apply Bool.eq_iff_iff.mpr
  unfold MapDiagram.step comma.step
  rw [decide_eq_true_iff]
  change (∃ k : Bool, (∀ c : Bool, c ≠ k → x.1 c = y.1 c) ∧
      (∀ c : Bool, c = k → steps f g stepA stepB true c (x.1 c) (y.1 c) = true ∨ x.1 c = y.1 c) ∧
      ∃ c : Bool, c = k ∧ steps f g stepA stepB true c (x.1 c) (y.1 c) = true) ↔
    ((stepA (x.1 true) (y.1 true) && decide (x.1 false = y.1 false)) ||
      (decide (x.1 true = y.1 true) && stepB (x.1 false) (y.1 false))) = true
  simp only [Bool.exists_bool, Bool.forall_bool, steps, ne_eq, not_true_eq_false,
    Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true, false_implies, true_implies,
    false_and, true_and, and_true, or_false, false_or, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- With one group, a step between two different states of a diagram of one
synchronous arrow is a step of the pullback. -/
theorem step_pullback (x y : (pair f g false).space.S) (hxy : x ≠ y) :
    (pair f g false).step (fun _ => true) (steps f g stepA stepB false) x y =
      pullback.step f g stepA stepB (((pair f g false).toPullback () rfl).map x)
        (((pair f g false).toPullback () rfl).map y) := by
  have hne : ¬ (x.1 true = y.1 true ∧ x.1 false = y.1 false) := by
    rintro ⟨h₁, h₂⟩
    apply hxy
    apply Subtype.ext
    funext c
    cases c
    · exact h₂
    · exact h₁
  have hne' : ((pair f g false).toPullback () rfl).map x ≠
      ((pair f g false).toPullback () rfl).map y := fun h =>
    hxy (by rw [← ofPullback_toPullback f g x, h, ofPullback_toPullback])
  apply Bool.eq_iff_iff.mpr
  unfold MapDiagram.step pullback.step
  rw [decide_eq_true_iff, decide_eq_false hne', Bool.not_false, Bool.and_true]
  change (∃ k : Bool, (∀ c : Bool, true ≠ k → x.1 c = y.1 c) ∧
      (∀ c : Bool, true = k → steps f g stepA stepB false c (x.1 c) (y.1 c) = true ∨
        x.1 c = y.1 c) ∧
      ∃ c : Bool, true = k ∧ steps f g stepA stepB false c (x.1 c) (y.1 c) = true) ↔
    ((stepA (x.1 true) (y.1 true) || decide (x.1 true = y.1 true)) &&
      (stepB (x.1 false) (y.1 false) || decide (x.1 false = y.1 false))) = true
  simp only [Bool.exists_bool, Bool.forall_bool, steps, ne_eq, not_true_eq_false,
    Bool.true_eq_false, not_false_eq_true, false_implies, true_implies,
    false_and, true_and, and_true, and_false, or_false, false_or, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq]
  tauto

end MapDiagram.pair

end Pair

/-! ## Formulas of a part read on the whole map -/

namespace Formula

/-- A formula of `Y` read on `X` along `r`: its conditions are read at the image
of each state, and `always` and implication range over the states of `X`. The
other constructors are pulled back. -/
def along {X Y : StateSpace} (r : StateMap X Y) : Formula Y → Formula X
  | always p => always fun x => p (r.map x)
  | top => top
  | bot => bot
  | and φ ψ => and (along r φ) (along r ψ)
  | or φ ψ => or (along r φ) (along r ψ)
  | imp φ ψ => imp (along r φ) (along r ψ)
  | φ => pull r φ

/-- Along a map that follows, a formula read on `X` holds where it holds at the
image. -/
theorem holds_along {X Y : StateSpace} {r : StateMap X Y} (hr : Follows r) :
    ∀ (φ : Formula Y) (x : X.S), (along r φ).holds x = φ.holds (r.map x)
  | always p, x => (pull_always hr p x).symm
  | top, _ => rfl
  | bot, _ => rfl
  | and φ ψ, x => by
      simp only [along, holds, holds_along hr φ x, holds_along hr ψ x]
  | or φ ψ, x => by
      simp only [along, holds, holds_along hr φ x, holds_along hr ψ x]
  | imp φ ψ, x => by
      simp only [along, holds, holds_along hr φ, holds_along hr ψ]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      constructor
      · intro h y hy hφ
        obtain ⟨x', hx', rfl⟩ := hr x y hy
        exact h x' hx' hφ
      · intro h x' hx' hφ
        exact h _ (r.mono _ _ hx') hφ
  | pull _ _, _ => rfl
  | ex _ _, _ => rfl
  | all _ _, _ => rfl
  | any _ _, _ => rfl
  | every _ _, _ => rfl

end Formula

/-! ## A published language with several consumers -/

section Star

variable {A P : StateSpace} {I : Type} [Fintype I] [DecidableEq I]

/-- A published language `P` with its owner `A` and consumers `B i`: the part
`none` is the owner and the part `some i` the consumer `i`, and the arrow `i` glues
the consumer `i` with the owner. -/
def MapDiagram.star (f : StateMap A P) (B : I → StateSpace) (g : ∀ i, StateMap (B i) P)
    (async : I → Bool) : MapDiagram where
  C := Option I
  X c := match c with
    | none => A
    | some i => B i
  E := I
  P _ := P
  owner _ := none
  consumer i := some i
  f _ := f
  g i := g i
  async := async

namespace MapDiagram.star

variable (f : StateMap A P) {B : I → StateSpace} {g : ∀ i, StateMap (B i) P}
  {async : I → Bool}

/-- The view of the consumer `i` at `b` agrees with the publication of `a`. -/
def Agrees (async : I → Bool) (i : I) (a : A.S) (b : (B i).S) : Prop :=
  if async i then P.le ((g i).map b) (f.map a) = true else f.map a = (g i).map b

theorem agrees_iff (x : ∀ c, ((star f B g async).X c).S) (i : I) :
    (star f B g async).agrees x i = true ↔ Agrees f (g := g) async i (x none) (x (some i)) := by
  change (if async i = true then P.le ((g i).map (x (some i))) (f.map (x none))
    else decide (f.map (x none) = (g i).map (x (some i)))) = true ↔ _
  unfold Agrees
  cases async i <;> simp

/-- The owner moves to `a'` and the consumer `i` to `b'`, in agreement: when every
other consumer glued synchronously follows, the other consumers can follow them,
those glued asynchronously standing still. -/
theorem extend {i : I} (hs : ∀ j, j ≠ i → async j = false → Follows (g j))
    (x : (star f B g async).space.S) (a' : A.S) (b' : (B i).S)
    (ha : A.le (x.1 none) a' = true) (hb : (B i).le (x.1 (some i)) b' = true)
    (hab : Agrees f (g := g) async i a' b') :
    ∃ y : (star f B g async).space.S, (star f B g async).space.le x y = true ∧
      y.1 none = a' ∧ y.1 (some i) = b' := by
  have key : ∀ j, ∃ b : (B j).S, (B j).le (x.1 (some j)) b = true ∧
      (j ≠ i → Agrees f (g := g) async j a' b) := by
    intro j
    by_cases hj : j = i
    · exact ⟨x.1 (some j), (B j).refl _, fun h => absurd hj h⟩
    have hx := (agrees_iff f x.1 j).mp (x.2 j)
    unfold Agrees at hx ⊢
    cases hj' : async j
    · simp only [hj', Bool.false_eq_true, if_false] at hx ⊢
      have hle : P.le ((g j).map (x.1 (some j))) (f.map a') = true := by
        rw [← hx]
        exact f.mono _ _ ha
      obtain ⟨b, hb, hv⟩ := hs j hj hj' _ _ hle
      exact ⟨b, hb, fun _ => hv.symm⟩
    · simp only [hj', if_true] at hx ⊢
      exact ⟨x.1 (some j), (B j).refl _, fun _ => P.trans _ _ _ hx (f.mono _ _ ha)⟩
  choose z hz₁ hz₂ using key
  let w : ∀ c, ((star f B g async).X c).S := fun c => match c with
    | none => a'
    | some j => Function.update z i b' j
  have hw : ∀ e, (star f B g async).agrees w e = true := by
    intro j
    rw [agrees_iff]
    by_cases hj : j = i
    · subst hj
      change Agrees f async j a' (Function.update z j b' j)
      rw [Function.update_self]
      exact hab
    · change Agrees f async j a' (Function.update z i b' j)
      rw [Function.update_of_ne hj]
      exact hz₂ j hj
  refine ⟨⟨w, hw⟩, ((star f B g async).space_le _ _).mpr fun c => ?_, rfl, ?_⟩
  · cases c with
    | none => exact ha
    | some j =>
      change (B j).le (x.1 (some j)) (Function.update z i b' j) = true
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hb
      · rw [Function.update_of_ne hj]
        exact hz₁ j
  · change Function.update z i b' i = b'
    exact Function.update_self _ _ _

/-- The restriction to a consumer glued asynchronously follows, when every other
consumer glued synchronously follows. -/
theorem toComma_follows (i : I) (h : async i = true)
    (hs : ∀ j, j ≠ i → async j = false → Follows (g j)) :
    Follows ((star f B g async).toComma i h) := by
  intro x q hq
  rw [comma_le, Bool.and_eq_true] at hq
  have hab : Agrees f (g := g) async i q.1.1 q.1.2 := by
    unfold Agrees
    rw [h]
    exact q.2
  obtain ⟨y, hy, h₁, h₂⟩ := extend f hs x q.1.1 q.1.2 hq.1 hq.2 hab
  refine ⟨y, hy, Subtype.ext ?_⟩
  change (y.1 none, y.1 (some i)) = q.1
  rw [h₁, h₂]
  rfl

/-- The restriction to a consumer glued synchronously follows, when every other
consumer glued synchronously follows. -/
theorem toPullback_follows (i : I) (h : async i = false)
    (hs : ∀ j, j ≠ i → async j = false → Follows (g j)) :
    Follows ((star f B g async).toPullback i h) := by
  intro x q hq
  rw [pullback_le, Bool.and_eq_true] at hq
  have hab : Agrees f (g := g) async i q.1.1 q.1.2 := by
    unfold Agrees
    rw [h]
    exact q.2
  obtain ⟨y, hy, h₁, h₂⟩ := extend f hs x q.1.1 q.1.2 hq.1 hq.2 hab
  refine ⟨y, hy, Subtype.ext ?_⟩
  change (y.1 none, y.1 (some i)) = q.1
  rw [h₁, h₂]
  rfl

/-- The owner part follows when every consumer glued synchronously follows. -/
theorem owner_follows (hs : ∀ j, async j = false → Follows (g j)) :
    Follows ((star f B g async).proj none) := by
  intro x a' ha
  have key : ∀ j, ∃ b : (B j).S, (B j).le (x.1 (some j)) b = true ∧
      Agrees f (g := g) async j a' b := by
    intro j
    have hx := (agrees_iff f x.1 j).mp (x.2 j)
    unfold Agrees at hx ⊢
    cases hj' : async j
    · simp only [hj', Bool.false_eq_true, if_false] at hx ⊢
      have hle : P.le ((g j).map (x.1 (some j))) (f.map a') = true := by
        rw [← hx]
        exact f.mono _ _ ha
      obtain ⟨b, hb, hv⟩ := hs j hj' _ _ hle
      exact ⟨b, hb, hv.symm⟩
    · simp only [hj', if_true] at hx ⊢
      exact ⟨x.1 (some j), (B j).refl _, P.trans _ _ _ hx (f.mono _ _ ha)⟩
  choose z hz₁ hz₂ using key
  let w : ∀ c, ((star f B g async).X c).S := fun c => match c with
    | none => a'
    | some j => z j
  refine ⟨⟨w, fun j => (agrees_iff f w j).mpr (hz₂ j)⟩,
    ((star f B g async).space_le _ _).mpr fun c => ?_, rfl⟩
  cases c with
  | none => exact ha
  | some j => exact hz₁ j

end MapDiagram.star

end Star

end DDD
