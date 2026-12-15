import DDD.Steps
import DDD.Lifecycle
import DDD.Runs
import DDD.Report

/-!
# Lifecycles and policies of a context map document

A context map document declares lifecycles of roots, the arrows along which a
consumer of a published language glues with its owner asynchronously, and
policies (`Json.lean`). This module gives them their meaning in the state spaces
of `Behaviour.lean` and `Runs.lean`, and checks them per aggregate.

- `Stages`: a lifecycle with its stages resolved, absent being `none`. Its order
  is the one its steps generate (`StateSpace.ofSteps`), so the steps generate
  the order by construction. A lifecycle whose steps reach every stage from
  absent is a lifecycle of `Lifecycle.lean` (`Stages.lifecycle`): no step enters
  absent, so absent is below every stage and above none (`Stages.le_none`).
- `Resolved`: a lifecycle of a document, with its context, its root and its
  attribute. Along a translation that sends an entity type `e` of a published
  language to the root, the published stage of a stage is read from the image of
  the attribute of the published language: a path from the attribute of the
  lifecycle through conversions (`stageImage`); a published language without a
  lifecycle on `e` is read by presence. The map of stages must be monotone
  (`stageMap?`).
- `Glued`: the owner and a consumer of a published language at one of its
  entity types, with their maps to the published stages, glued asynchronously
  (`comma`) or synchronously (`pullback`).
- `Space`: the states of one aggregate as policies read them, a lifecycle alone
  (`Resolved.space`) or a gluing (`Glued.space`), with their steps and fair
  steps.
- `StatePred.eval` and `PolicyFormula.formula`: conditions as predicates on
  states, and formulas as formulas of `Behaviour.lean`.

A policy claims, from the states where its condition `when` holds, either that a
formula holds, or that every fair run reaches a condition. `Policy.check` decides
the claim on the states of one aggregate: the formula `□ when → φ` at every
state, or `stuck` empty from every state where `when` holds. It is sound
(`Policy.holds_of_check`, `Policy.inevitably_of_check`), and aggregates are
independent, so the claim holds for every family of aggregates
(`Policy.holds_family`, `Policy.inevitably_family`), by
`Formula.holds_every_members` and `inevitably_pi`.

`MapDoc.behaviour` lists the claims of a document about behaviour, each with the
context or the arrow it belongs to, its check and the problems that explain a
failure:

- each lifecycle: its root is an entity type of the context and no member of an
  aggregate; its attribute exists and has a finite value type; its steps name
  stages; the steps reach every stage from absent; each event type a step emits
  is an event type of a published language of the context;
- each publishing arrow whose published language declares a lifecycle on an
  entity type: the owner's stages map monotonically to the published stages;
- each arrow out of a published language into a consumer with a lifecycle on the
  image of an entity type: the consumer's stages map monotonically to the
  published stages, and the consumer follows the published language
  (`Follows`, by `follows_of_followWitness`);
- each policy, checked on the states of one aggregate;
- each arrow marked as asynchronous: it goes out of a published language into a
  consumer.
-/

namespace DDD

open Lean

/-! ## Stages -/

/-- The index of a name in a list. -/
def nameIx (names : List String) (s : String) : Option (Fin names.length) :=
  (List.finRange names.length).find? fun i => names.get i == s

/-- A lifecycle with its stages resolved: the names of its stages, its steps as
pairs of stages, from a stage or from absent (`none`), with whether each is fair,
and for each event type the stages that a step emitting it enters. -/
structure Stages where
  names : List String
  steps : List (Option (Fin names.length) × Fin names.length × Bool)
  emits : List (String × Fin names.length)

namespace Stages

variable (st : Stages)

/-- The stages and absent. -/
abbrev T : Type := Option (Fin st.names.length)

/-- A step of the lifecycle. -/
def step (x y : st.T) : Bool := st.steps.any fun s => s.1 == x && some s.2.1 == y

/-- A fair step of the lifecycle. -/
def fair (x y : st.T) : Bool := st.steps.any fun s => s.2.2 && s.1 == x && some s.2.1 == y

/-- The stages, ordered by reachability along the steps. -/
def space : StateSpace := StateSpace.ofSteps st.T st.step

/-- The name of a stage; none for absent. -/
def name : st.T → Option String
  | none => none
  | some i => some (st.names.get i)

/-- Absent and the stages, as a list. -/
def all : List st.T := none :: (List.finRange st.names.length).map some

theorem mem_all (x : st.T) : x ∈ st.all := by
  cases x with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))

/-- An event type has occurred: the stage is at or after a stage that a step
emitting it enters. -/
def occurred (e : String) (x : st.space.S) : Bool :=
  st.emits.any fun d => d.1 == e && st.space.le (some d.2) x

/-- The steps reach every stage from absent. -/
def Reached : Prop := ∀ x : st.space.S, st.space.le none x = true

instance : Decidable st.Reached := by
  unfold Reached
  infer_instance

theorem step_le (x y : st.space.S) (h : st.step x y = true) : st.space.le x y = true :=
  ofSteps_step_le x y h

/-- No step enters absent. -/
theorem step_none (x : st.T) : st.step x none = false := by
  simp only [step, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false,
    not_false_eq_true, implies_true]

/-- Absent is above no stage. -/
theorem le_none {x : st.space.S} (h : st.space.le x none = true) : x = none := by
  by_contra hx
  have hmem : (none : st.T) ∈ Finset.univ.filter fun y : st.T => y ≠ none :=
    ofSteps_le_mem (step := st.step) (R := Finset.univ.filter fun y : st.T => y ≠ none)
      (by simpa using hx)
      (fun u _ v huv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro rfl
        rw [st.step_none] at huv
        exact Bool.false_ne_true huv) h
  simp at hmem

/-- A lifecycle whose steps reach every stage is a lifecycle of `Lifecycle.lean`,
with a reading of the stage of each entity of its root. -/
def lifecycle (root : String) (read : FinState LitK → ℕ → st.space.S) (h : st.Reached) :
    Lifecycle where
  stages := st.space
  root := root
  absent := none
  absent_le := h
  only_absent _ hx := st.le_none hx
  read := read

end Stages

/-- The lifecycle by presence: one stage, `present`, entered at creation. -/
def presenceStages : Stages where
  names := ["present"]
  steps := [(none, ⟨0, by decide⟩, false)]
  emits := []

/-- The name of a stage written as a literal. -/
def Lit.stageName : Lit → Option String
  | .text s => some s
  | .bool b => some (toString b)
  | _ => none

/-- A stage as a literal of its value type. -/
def stageLit (v : ValueType) (s : String) : Lit :=
  if v = .bool then .bool (s == "true") else .text s

/-- A lifecycle of a context map document: its context, its root, its attribute
with its value type, none for a lifecycle by presence, and its stages. -/
structure Resolved where
  context : String
  root : String
  attr : Option (String × ValueType)
  st : Stages

namespace Resolved

variable (r : Resolved)

/-- The stage of the entity `i` of the root in a finite state: absent when there
is no such entity, otherwise the value of the attribute. -/
def read (X : FinState LitK) (i : ℕ) : r.st.T :=
  if i < X.size r.root then
    match r.attr with
    | none => nameIx r.st.names "present"
    | some (a, _) => ((X.attrCol r.root a).bind (·[i]?)).bind fun l =>
        (Lit.stageName l.2).bind (nameIx r.st.names)
  else none

/-- A stage, for the reports. -/
def stageText (x : r.st.T) : String := (r.st.name x).getD "absent"

end Resolved

namespace LifecycleDecl

variable (L : TypeList) (S : Schema) (d : LifecycleDecl)

/-- The attribute of a declared lifecycle with its value type, and the names of
its stages: the values of the value type, or `present` for a lifecycle by
presence. -/
def stageNames : Except String (Option (String × ValueType) × List String) :=
  match d.attr with
  | none => pure (none, ["present"])
  | some a => match S.attr? d.root a with
    | none => throw s!"{d.root} has no attribute {a}"
    | some att => match L.values? att.tgt with
      | some vs => pure (some (a, att.tgt), vs)
      | none => throw s!"the value type {att.tgt.text} of {d.root}.{a} has no finite list of \
          values, so its values cannot be stages"

/-- The declared lifecycle in the context `c`, with the stages resolved. Steps
that name no stage are left out. -/
def resolve (c : String) (attr : Option (String × ValueType)) (names : List String) :
    Resolved where
  context := c
  root := d.root
  attr := attr
  st := { names
          steps := d.steps.filterMap fun s => do
            let t ← nameIx names s.target
            let f ← match s.source with
              | none => some none
              | some x => (nameIx names x).map some
            pure (f, t, s.fair)
          emits := d.steps.flatMap fun s => match nameIx names s.target with
            | some t => s.emits.map fun e => (e, t)
            | none => [] }

/-- The names that steps give to stages and that are not stages. -/
def unknownStages (names : List String) : List String :=
  ((d.steps.flatMap fun s => s.source.toList ++ [s.target]).filter
    fun n => !names.contains n).eraseDups

end LifecycleDecl

/-! ## Stages along a translation -/

section StageMap

variable (L : TypeList) (T : Translation) (e : String) (p r : Resolved)

/-- The published stage of the stage `j` of `r`, along a translation `T` that sends
the entity type `e` of a published language with stages `p` to the root of `r`:
`present` for a published language read by presence; otherwise the value of the
attribute of `p` in the image, a path from the attribute of `r` through
conversions. -/
def stageImage (j : Fin r.st.names.length) : Except String (Fin p.st.names.length) :=
  let s := r.st.names.get j
  match p.attr with
  | none => match nameIx p.st.names "present" with
    | some i => pure i
    | none => throw s!"{e} in {p.context} has no stage present"
  | some (aP, _) =>
    match r.attr, T.gen (.entity e) aP with
    | some (aR, vR), b :: convs =>
      if b = aR then
        match L.applyLit vR convs (stageLit vR s) with
        | .ok l => match (Lit.stageName l).bind (nameIx p.st.names) with
          | some i => pure i
          | none => throw s!"the stage {s} of {r.root} in {r.context} is published as \
              {l.render}, which is not a stage of {e} in {p.context}"
        | .error m => throw s!"the stage {s} of {r.root} in {r.context} cannot be published \
            as a stage of {e} in {p.context}: {m}"
      else throw s!"{p.context} reads the stage of {e} from {aP}, which goes to \
        {pathText (b :: convs)} in {r.context}, not to {aR}, the attribute of the lifecycle of \
        {r.root}"
    | none, _ => throw s!"{p.context} reads the stage of {e} from {aP}, but the lifecycle of \
        {r.root} in {r.context} is by presence"
    | some _, [] => throw s!"{p.context} reads the stage of {e} from {aP}, which goes to no \
        attribute of {r.root} in {r.context}"

/-- The published stages of the stages of `r`; absent goes to absent. -/
def stageMap : r.st.T → p.st.T
  | none => none
  | some j => (stageImage L T e p r j).toOption

/-- The stages of `r` without a published stage, with the reason. -/
def stageErrors : List String :=
  (List.finRange r.st.names.length).filterMap fun j => match stageImage L T e p r j with
    | .error m => some m
    | .ok _ => none

/-- The map of stages, when it is monotone. -/
def stageMap? : Option (StateMap r.st.space p.st.space) :=
  if h : ∀ x y : r.st.space.S, r.st.space.le x y = true →
      p.st.space.le (stageMap L T e p r x) (stageMap L T e p r y) = true then
    some ⟨stageMap L T e p r, h⟩
  else none

/-- Two stages, the second reachable from the first, whose published stages are
not in that order. -/
def stageMapWitness : Option (r.st.T × r.st.T) :=
  (r.st.all.flatMap fun x => r.st.all.map fun y => (x, y)).find? fun q =>
    r.st.space.le q.1 q.2 && !p.st.space.le (stageMap L T e p r q.1) (stageMap L T e p r q.2)

end StageMap

/-- A stage of the consumer and a published stage reachable from its view, that no
stage of the consumer reachable from it reads as: the consumer does not follow.
Stages are tried before absent. -/
def followWitness (p r : Resolved) (g : StateMap r.st.space p.st.space) :
    Option (r.st.T × p.st.T) :=
  ((r.st.all.drop 1 ++ [none]).flatMap fun b => p.st.all.map fun q => (b, q)).find? fun q =>
    p.st.space.le (g.map q.1) q.2 &&
      !(r.st.all.any fun b' => r.st.space.le q.1 b' && decide (g.map b' = q.2))

/-- Without a witness, the consumer follows. -/
theorem follows_of_followWitness (p r : Resolved) (g : StateMap r.st.space p.st.space)
    (h : followWitness p r g = none) : Follows g := by
  intro b q hle
  have hb : b ∈ r.st.all.drop 1 ++ [none] := by
    cases b with
    | none => exact List.mem_append_right _ (List.mem_singleton_self _)
    | some i =>
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  have hq := List.find?_eq_none.mp h (b, q)
    (List.mem_flatMap.mpr ⟨b, hb, List.mem_map_of_mem (p.st.mem_all q)⟩)
  simp only [hle, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.not_eq_false] at hq
  obtain ⟨b', -, hb'⟩ := List.any_eq_true.mp hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  exact ⟨b', hb'.1, hb'.2⟩

/-! ## The states of one aggregate -/

/-- A state space of one aggregate as the policies read it: its steps and fair
steps; its parts, each a context with the names of its stages and the stage of
the part at each state, none when absent; the event types that steps emit and
whether one has occurred; whether it glues a consumer, and whether the view is
consistent with the publication; and a list of its states, for the reports. -/
structure Space where
  X : StateSpace
  step : X.S → X.S → Bool
  fair : X.S → X.S → Bool
  step_le : ∀ x y, step x y = true → X.le x y = true
  parts : List (String × List String × (X.S → Option String))
  events : List String
  occurred : String → X.S → Bool
  glued : Bool
  consistent : X.S → Bool
  states : List X.S

/-- The states of one aggregate of a lifecycle alone. -/
def Resolved.space (r : Resolved) : Space where
  X := r.st.space
  step := r.st.step
  fair := r.st.fair
  step_le := r.st.step_le
  parts := [(r.context, r.st.names, r.st.name)]
  events := (r.st.emits.map (·.1)).eraseDups
  occurred := r.st.occurred
  glued := false
  consistent _ := true
  states := r.st.all

/-- The owner and a consumer of a published language at one of its entity types,
with the maps of their stages to the published stages, glued asynchronously or
synchronously. -/
structure Glued where
  owner : Resolved
  consumer : Resolved
  pl : Resolved
  f : StateMap owner.st.space pl.st.space
  g : StateMap consumer.st.space pl.st.space
  async : Bool

namespace Glued

variable (G : Glued)

/-- The states of one aggregate of an asynchronous gluing. -/
def commaSpace : Space where
  X := comma G.f G.g
  step := comma.step G.f G.g G.owner.st.step G.consumer.st.step
  fair := comma.step G.f G.g G.owner.st.fair G.consumer.st.fair
  step_le := comma.step_le G.f G.g G.owner.st.step_le G.consumer.st.step_le
  parts := [(G.owner.context, G.owner.st.names, fun q => G.owner.st.name q.1.1),
    (G.consumer.context, G.consumer.st.names, fun q => G.consumer.st.name q.1.2)]
  events := (G.owner.st.emits.map (·.1) ++ G.consumer.st.emits.map (·.1)).eraseDups
  occurred ev q := G.owner.st.occurred ev q.1.1 || G.consumer.st.occurred ev q.1.2
  glued := true
  consistent := comma.consistent G.f G.g
  states := G.owner.st.all.flatMap fun a => G.consumer.st.all.filterMap fun b =>
    if h : G.pl.st.space.le (G.g.map b) (G.f.map a) = true then some ⟨(a, b), h⟩ else none

/-- The states of one aggregate of a synchronous gluing. -/
def pullbackSpace : Space where
  X := pullback G.f G.g
  step := pullback.step G.f G.g G.owner.st.step G.consumer.st.step
  fair := pullback.step G.f G.g G.owner.st.fair G.consumer.st.fair
  step_le := pullback.step_le G.f G.g G.owner.st.step_le G.consumer.st.step_le
  parts := [(G.owner.context, G.owner.st.names, fun q => G.owner.st.name q.1.1),
    (G.consumer.context, G.consumer.st.names, fun q => G.consumer.st.name q.1.2)]
  events := (G.owner.st.emits.map (·.1) ++ G.consumer.st.emits.map (·.1)).eraseDups
  occurred ev q := G.owner.st.occurred ev q.1.1 || G.consumer.st.occurred ev q.1.2
  glued := true
  consistent _ := true
  states := G.owner.st.all.flatMap fun a => G.consumer.st.all.filterMap fun b =>
    if h : G.f.map a = G.g.map b then some ⟨(a, b), h⟩ else none

/-- The states of one aggregate of the gluing. -/
def space : Space := if G.async then G.commaSpace else G.pullbackSpace

end Glued

namespace Space

variable (sp : Space)

/-- A state, for the reports: the stage of each part. -/
def describe (x : sp.X.S) : String :=
  ", ".intercalate (sp.parts.map fun c => s!"{c.1} {(c.2.2 x).getD "absent"}")

/-- A state, for the reports as data: from the context of each part to its stage,
`absent` when it has none. -/
def stateJson (x : sp.X.S) : Json :=
  Json.mkObj (sp.parts.map fun c => (c.1, Json.str ((c.2.2 x).getD "absent")))

end Space

/-! ## Conditions and formulas -/

namespace StatePred

/-- A condition as a predicate on the states of one aggregate. -/
def eval (sp : Space) : StatePred → sp.X.S → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .stage c ss, x => match sp.parts.lookup c with
    | some (_, rd) => match rd x with
      | some s => ss.contains s
      | none => false
    | none => false
  | .present c, x => match sp.parts.lookup c with
    | some (_, rd) => (rd x).isSome
    | none => false
  | .occurred ev, x => sp.occurred ev x
  | .consistent, x => sp.consistent x
  | .and p q, x => p.eval sp x && q.eval sp x
  | .or p q, x => p.eval sp x || q.eval sp x
  | .not p, x => !p.eval sp x

/-- The names of a condition that the space does not have: contexts that are not
parts, stages that are not stages of their part, event types that no step emits,
and consistency outside a gluing. -/
def problems (sp : Space) : StatePred → List String
  | .stage c ss => match sp.parts.lookup c with
    | some (names, _) => (ss.filter fun s => !names.contains s).map fun s =>
        s!"{s} is not a stage of {c}"
    | none => [s!"{c} is not a part of these states"]
  | .present c => if (sp.parts.lookup c).isSome then [] else
      [s!"{c} is not a part of these states"]
  | .occurred ev => if sp.events.contains ev then [] else [s!"no step emits {ev}"]
  | .consistent => if sp.glued then [] else
      ["consistency is a condition on a consumer glued with an owner"]
  | .and p q | .or p q => p.problems sp ++ q.problems sp
  | .not p => p.problems sp
  | .tt | .ff => []

end StatePred

namespace PolicyFormula

/-- A formula of a policy as a formula of `Behaviour.lean`. -/
def formula (sp : Space) : PolicyFormula → Formula sp.X
  | .always p => .always (p.eval sp)
  | .tt => .top
  | .ff => .bot
  | .and φ ψ => .and (φ.formula sp) (ψ.formula sp)
  | .or φ ψ => .or (φ.formula sp) (ψ.formula sp)
  | .imp φ ψ => .imp (φ.formula sp) (ψ.formula sp)
  | .not φ => (φ.formula sp).not

/-- The problems of the conditions of a formula. -/
def problems (sp : Space) : PolicyFormula → List String
  | .always p => p.problems sp
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.problems sp ++ ψ.problems sp
  | .not φ => φ.problems sp
  | .tt | .ff => []

end PolicyFormula

namespace Policy

variable (sp : Space) (pol : Policy)

/-- The formula that a policy claims at every state: from the states where its
condition holds on, the formula holds. -/
def formula (φ : PolicyFormula) : Formula sp.X :=
  (Formula.always (pol.when.eval sp)).imp (φ.formula sp)

/-- The check of a policy on the states of one aggregate. -/
def check : Bool :=
  match pol.claim with
  | .holds φ => decide (∀ x, (pol.formula sp φ).holds x = true)
  | .inevitably p => decide (∀ x, pol.when.eval sp x = true →
      stuck sp.X sp.fair (p.eval sp) x (Fintype.card sp.X.S) = ∅)

/-- The problems of the conditions of a policy. -/
def problems : List String :=
  pol.when.problems sp ++ match pol.claim with
    | .holds φ => φ.problems sp
    | .inevitably p => p.problems sp

variable {sp pol}

/-- A policy whose check passes holds at every state of one aggregate. -/
theorem holds_of_check {φ : PolicyFormula} (hc : pol.claim = .holds φ) (h : pol.check sp = true) :
    ∀ x, (pol.formula sp φ).holds x = true := by
  simp only [check, hc] at h
  exact of_decide_eq_true h

/-- A liveness policy whose check passes: from every state where its condition
holds, every fair run reaches its claim. -/
theorem inevitably_of_check {p : StatePred} (hc : pol.claim = .inevitably p)
    (h : pol.check sp = true) :
    ∀ x, pol.when.eval sp x = true → Inevitably sp.step sp.fair (p.eval sp) x := by
  simp only [check, hc] at h
  intro x hx
  exact inevitably_of_stuck sp.step_le (of_decide_eq_true h x hx)

/-- A policy whose check passes holds of every aggregate of every family. -/
theorem holds_family {φ : PolicyFormula} (hc : pol.claim = .holds φ) (h : pol.check sp = true)
    (n : ℕ) (s : (StateSpace.pi (Fin n) sp.X).S) :
    (Formula.every (StateSpace.pi.members sp.X) fun i =>
      Formula.pull (StateSpace.pi.proj sp.X i) (pol.formula sp φ)).holds s = true :=
  (Formula.holds_every_members _ s).mpr fun i => holds_of_check hc h (s i)

/-- A liveness policy whose check passes, with a claim that persists: in every
family, every fair run from a state where the condition holds of each aggregate
reaches a state where the claim holds of all of them. -/
theorem inevitably_family {p : StatePred} (hc : pol.claim = .inevitably p)
    (h : pol.check sp = true)
    (hp : ∀ x y, sp.X.le x y = true → p.eval sp x = true → p.eval sp y = true) (n : ℕ)
    (s : (StateSpace.pi (Fin n) sp.X).S) (hs : ∀ i, pol.when.eval sp (s i) = true) :
    Inevitably (StateSpace.pi.step sp.step) (StateSpace.pi.step sp.fair)
      (fun t => decide (∀ i, p.eval sp (t i) = true)) s :=
  inevitably_pi sp.step_le _ hp s fun i => inevitably_of_check hc h (s i) (hs i)

variable (sp pol)

/-- Why the check of a policy fails, with the states as data (`state`, and
`states` for a liveness policy): a state from which the condition holds and the
formula does not, which there is when `□ when → φ` fails at some state; or a
state where the condition holds and the states among which fair runs may stay
without reaching the claim. -/
def failure : Option (String × List (String × Json)) :=
  match pol.claim with
  | .holds φ => (sp.states.find? fun x =>
        (Formula.always (pol.when.eval sp)).holds x && !(φ.formula sp).holds x).map fun x =>
      (s!"the policy {pol.name} does not hold from the state {sp.describe x}, where its \
        condition holds from then on", [("state", sp.stateJson x)])
  | .inevitably p => (sp.states.find? fun x => pol.when.eval sp x &&
        !decide (stuck sp.X sp.fair (p.eval sp) x (Fintype.card sp.X.S) = ∅)).map fun x =>
      let rest := sp.states.filter fun y =>
        decide (y ∈ stuck sp.X sp.fair (p.eval sp) x (Fintype.card sp.X.S))
      (s!"the policy {pol.name} is not shown to be inevitable from the state {sp.describe x}: \
        fair runs may stay among the states {"; ".intercalate (rest.map sp.describe)}, \
        where it does not hold",
        [("state", sp.stateJson x), ("states", Json.arr (rest.map sp.stateJson).toArray)])

end Policy

/-! ## The claims of a document -/

/-- A claim of a document about behaviour: the context or the arrow it belongs
to, a sentence, its check, and the problems that explain a failure. -/
structure BehaviourClaim where
  context : Option String := none
  arrow : Option String := none
  describe : String
  ok : Bool
  problems : List Json

namespace MapDoc

variable (M : MapDoc)

/-- The lifecycles declared in the context `c`. -/
def lifecyclesOf (c : String) : List LifecycleDecl :=
  (M.lifecycles.filter (·.1 == c)).map (·.2)

/-- The lifecycle of the root `e` declared in the context `c`, resolved in the
full schema of `c`. -/
def resolved? (c e : String) : Option Resolved := do
  let d ← (M.lifecyclesOf c).find? (·.root == e)
  let S ← M.certificate.schema? c
  let (a, names) ← (d.stageNames M.valueTypes S).toOption
  pure (d.resolve c a names)

/-- The stages of an entity type of a published language: its lifecycle, or
presence. -/
def plResolved (p e : String) : Resolved :=
  (M.resolved? p e).getD ⟨p, e, none, presenceStages⟩

/-- The publishing arrow out of a context, if it is a published language. -/
def ownerArrow? (p : String) : Option (String × String × String × Translation) :=
  M.arrows.find? fun a => a.2.1 == p && M.published.contains a.1

/-- An arrow out of a published language that is not its publishing arrow: its
target consumes the language. -/
def isConsumer (a : String × String × String × Translation) : Bool :=
  !M.published.contains a.1 && (M.ownerArrow? a.2.1).isSome

/-- The gluing of the owner of the source of the arrow `a` and of its target, at
the entity type `e` of the source. -/
def glue? (a : String × String × String × Translation) (e : String) : Except String Glued := do
  let some o := M.ownerArrow? a.2.1 | throw s!"{a.2.1} is not a published language"
  let p := M.plResolved a.2.1 e
  let some ro := M.resolved? o.2.2.1 (o.2.2.2.ent e)
    | throw s!"{o.2.2.1} declares no lifecycle of {o.2.2.2.ent e}"
  let some rc := M.resolved? a.2.2.1 (a.2.2.2.ent e)
    | throw s!"{a.2.2.1} declares no lifecycle of {a.2.2.2.ent e}"
  unless (stageErrors M.valueTypes o.2.2.2 e p ro).isEmpty do
    throw s!"the stages of {ro.root} in {ro.context} are not all published"
  unless (stageErrors M.valueTypes a.2.2.2 e p rc).isEmpty do
    throw s!"the stages of {rc.root} in {rc.context} do not all read as published stages"
  let some f := stageMap? M.valueTypes o.2.2.2 e p ro
    | throw s!"the stages of {ro.root} in {ro.context} do not go monotonically to those of \
        {e} in {a.2.1}"
  let some g := stageMap? M.valueTypes a.2.2.2 e p rc
    | throw s!"the stages of {rc.root} in {rc.context} do not go monotonically to those of \
        {e} in {a.2.1}"
  pure ⟨ro, rc, p, f, g, M.asynchronous.contains a.1⟩

/-- An event type emitted in the context `c` by a step of the lifecycle of
`root`: an event type of a published language of `c` with a reference to an
entity type that the publishing arrow sends to `root`. -/
def emitsOk (c root ev : String) : Bool :=
  M.arrows.any fun a => a.2.2.1 == c && M.published.contains a.1 &&
    M.events.any fun e => e.1 == a.2.1 && e.2.name == ev && e.2.refs.any fun r =>
      a.2.2.2.ent r.2 == root

/-- The problems of a lifecycle declared in the context `c`. -/
def lifecycleProblems (c : String) (d : LifecycleDecl) : List Json :=
  let loc := [("context", Json.str c), ("root", Json.str d.root)]
  match M.certificate.schema? c with
  | none => [problemJson "unknownSchema" [("schema", .str c), ("root", .str d.root)]
      s!"the lifecycle of {d.root} is declared in {c}, which is not a context"]
  | some S =>
    let root := (if S.entities.contains d.root then [] else
        [problemJson "lifecycleRoot" loc s!"{d.root} is not an entity type of {c}"]) ++
      match S.aggregates.find? fun A => (A.members.map (·.entity)).contains d.root with
      | some A => [problemJson "lifecycleRoot" loc s!"{d.root} is a member of the aggregate \
          {A.root} in {c}: a lifecycle belongs to a root"]
      | none => []
    let dup := if (M.lifecyclesOf c).countP (·.root == d.root) > 1 then
        [problemJson "duplicateLifecycle" loc s!"{c} declares more than one lifecycle of {d.root}"]
      else []
    let events := (d.steps.flatMap (·.emits)).eraseDups.filter fun ev => !M.emitsOk c d.root ev
    root ++ dup ++ (events.map fun ev => problemJson "unknownEvent" (loc ++ [("event", .str ev)])
      s!"a step of the lifecycle of {d.root} in {c} emits {ev}, which is not an event type of a \
        published language of {c} with a reference to {d.root}") ++
    match d.stageNames M.valueTypes S with
    | .error m => [problemJson "lifecycleAttribute" loc m]
    | .ok (a, names) =>
      let r := d.resolve c a names
      match d.unknownStages names with
      | [] => ((List.finRange names.length).filter fun i => !r.st.space.le none (some i)).map
          fun i => problemJson "unreachedStage" (loc ++ [("stage", .str (names.get i))])
            s!"no sequence of steps of the lifecycle of {d.root} in {c} reaches the stage \
              {names.get i} from the creation of {d.root}"
      | ns => ns.map fun n => problemJson "unknownStage" (loc ++ [("stage", .str n)])
          s!"a step of the lifecycle of {d.root} in {c} names {n}, which is not one of its \
            stages {", ".intercalate names}"

/-- The problems of the map of stages of `r` to the published stages of `e` along
the arrow `a`. -/
def stageMapProblems (a : String × String × String × Translation) (e : String) (p r : Resolved) :
    List Json :=
  let loc := [("arrow", Json.str a.1), ("entity", Json.str e), ("root", Json.str r.root)]
  match stageErrors M.valueTypes a.2.2.2 e p r with
  | [] => match stageMapWitness M.valueTypes a.2.2.2 e p r with
    | some (x, y) => [problemJson "stageMapNotMonotone" loc
        s!"{r.root} in {r.context} reaches {r.stageText y} from {r.stageText x}, but the \
          published stage {p.stageText (stageMap M.valueTypes a.2.2.2 e p r y)} of {e} in \
          {p.context} is not reachable from {p.stageText (stageMap M.valueTypes a.2.2.2 e p r x)}"]
    | none => []
  | ms => ms.map (problemJson "stageNotPublished" loc)

/-- The policy as a claim, checked on the states `sp` of one aggregate. -/
def policyClaim (describe : String) (context arrow : Option String)
    (loc : List (String × Json)) (pol : Policy) (sp : Except String Space) : BehaviourClaim :=
  match sp with
  | .error m =>
    { context, arrow, describe, ok := false
      problems :=
        [problemJson "policyUnchecked" loc s!"the policy {pol.name} is not checked: {m}"] }
  | .ok sp => match pol.problems sp with
    | [] => match pol.failure sp with
      | none => { context, arrow, describe, ok := pol.check sp, problems := [] }
      | some (m, fs) => { context, arrow, describe, ok := false
                          problems := [problemJson "policyFails" (loc ++ fs) m] }
    | ms => { context, arrow, describe, ok := false
              problems := ms.map (problemJson "policyCondition" loc) }

/-- The claims of a document about behaviour: its lifecycles and their policies,
the maps of stages of the owners and of the consumers of its published languages,
whether each consumer follows, the policies of its arrows, and the arrows marked
as asynchronous. -/
def behaviour : List BehaviourClaim :=
  let lifecycles := M.lifecycles.flatMap fun (c, d) =>
    let ps := M.lifecycleProblems c d
    let known := (M.certificate.schema? c).isSome
    { context := if known then some c else none, ok := ps.isEmpty, problems := ps
      describe := s!"the lifecycle of {d.root} in {c} reaches each of its stages" } ::
    d.policies.map fun pol =>
      policyClaim s!"the policy {pol.name} of {d.root} in {c} holds"
        (if known then some c else none) none
        [("context", .str c), ("root", .str d.root), ("policy", .str pol.name)] pol
        (match M.resolved? c d.root with
          | some r => pure r.space
          | none => throw s!"the lifecycle of {d.root} in {c} does not resolve")
  let owners := M.arrows.flatMap fun o =>
    if !M.published.contains o.1 then [] else
    let entities := ((M.certificate.schema? o.2.1).map (·.entities)).getD []
    (M.lifecyclesOf o.2.1).filterMap fun d => if !entities.contains d.root then none else
      let p := M.plResolved o.2.1 d.root
      let ps := match M.resolved? o.2.2.1 (o.2.2.2.ent d.root) with
        | some r => M.stageMapProblems o d.root p r
        | none => [problemJson "missingLifecycle"
            [("arrow", .str o.1), ("entity", .str d.root), ("root", .str (o.2.2.2.ent d.root))]
            s!"{o.2.1} publishes stages of {d.root}, but {o.2.2.1} declares no lifecycle of \
              {o.2.2.2.ent d.root}"]
      some { arrow := some o.1, ok := ps.isEmpty, problems := ps
             describe := s!"the stages of {o.2.2.2.ent d.root} in {o.2.2.1} go monotonically \
               to the published stages of {d.root} in {o.2.1}" }
  let consumers := M.arrows.flatMap fun a =>
    if !M.isConsumer a then [] else
    ((M.certificate.schema? a.2.1).map (·.entities)).getD [] |>.filterMap fun e =>
      (M.resolved? a.2.2.1 (a.2.2.2.ent e)).map fun r =>
        let p := M.plResolved a.2.1 e
        let how := if M.asynchronous.contains a.1 then "asynchronously" else "synchronously"
        let ps := match M.stageMapProblems a e p r, stageMap? M.valueTypes a.2.2.2 e p r with
          | [], some g => match followWitness p r g with
            | some (b, q) => [problemJson "notFollowing"
                [("arrow", .str a.1), ("entity", .str e), ("root", .str r.root),
                  ("stage", .str (r.stageText b)), ("published", .str (p.stageText q))]
                s!"{a.2.2.1} does not follow {a.2.1} on {e}: from the stage {r.stageText b} of \
                  {r.root}, the published stage {p.stageText q} is reachable, and no stage of \
                  {r.root} reachable from {r.stageText b} reads as it"]
            | none => []
          | ps, _ => ps
        { arrow := some a.1, describe := s!"{a.2.2.1} follows {a.2.1} on {e}, {how}",
          ok := ps.isEmpty, problems := ps }
  let policies := M.policies.map fun (n, e, pol) =>
    let loc := [("arrow", Json.str n), ("entity", Json.str e), ("policy", Json.str pol.name)]
    let a? := M.arrows.find? (·.1 == n)
    policyClaim s!"the policy {pol.name} of {n} on {e} holds" none
      (a?.map (·.1)) loc pol
      (match a? with
        | none => throw s!"{n} is not an arrow"
        | some a => if M.isConsumer a then
            match M.glue? a e with
            | .ok G => .ok G.space
            | .error m => .error m
          else throw s!"{n} does not go out of a published language into a consumer")
  let async := M.asynchronous.map fun n =>
    let ok := (M.arrows.find? (·.1 == n)).any M.isConsumer
    { arrow := if (M.arrows.find? (·.1 == n)).isSome then some n else none, ok
      describe := s!"the arrow {n}, which glues asynchronously, goes out of a published \
        language into a consumer"
      problems := if ok then [] else [problemJson "asynchronousArrow" [("arrow", .str n)]
        s!"{n} is marked as asynchronous, but it does not go out of a published language into \
          a consumer"] }
  lifecycles ++ owners ++ consumers ++ policies ++ async

end MapDoc

end DDD
