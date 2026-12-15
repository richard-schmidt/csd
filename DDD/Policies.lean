import DDD.Steps
import DDD.Lifecycle
import DDD.Runs
import DDD.MapSpace
import DDD.Report

/-!
# Lifecycles and policies of a context map document

A context map document declares lifecycles of roots, the arrows along which a
consumer of a published language glues with its owner asynchronously, and
policies of arrows and of published languages (`Json.lean`). This module gives
them their meaning in the state spaces of `Behaviour.lean`, `Runs.lean` and
`MapSpace.lean`, and checks them per aggregate.

- `Stages`: a lifecycle with its stages resolved, absent being `none`. Its order
  is the one its steps generate (`StateSpace.ofSteps`), so the steps generate
  the order by construction; it is read in a table of the stages reachable from
  each stage, computed once (`Stages.reach`, `Stages.space_le`). A lifecycle whose
  steps reach every stage from
  absent is a lifecycle of `Lifecycle.lean` (`Stages.lifecycle`): no step enters
  absent, so absent is below every stage and above none (`Stages.le_none`).
- `Resolved`: a lifecycle of a document, with its context, its root and its
  attribute. Along a translation that sends an entity type `e` of a published
  language to the root, the published stage of a stage is read from the image of
  the attribute of the published language: a path from the attribute of the
  lifecycle through conversions (`stageImage`); a published language without a
  lifecycle on `e` is read by presence. The map of stages, tabulated once, must
  be monotone (`stageMap?`).
- `Glued`: the owner and a consumer of a published language at one of its
  entity types, with their maps to the published stages, glued asynchronously
  (`comma`) or synchronously (`pullback`).
- `Link`: an arrow of the whole map between two lifecycles of a list. The
  lifecycles linked to the owner's lifecycle of a published language, directly or
  through other published languages, and the arrows between them form a diagram
  of `MapSpace.lean` (`Link.diagram`); the parts glued synchronously move together
  (`Link.group`).
- `Space`: the states of one aggregate as policies read them, a lifecycle alone
  (`Resolved.space`), a gluing (`Glued.space`) or the whole map (`Link.space`,
  `MapDoc.wholeSpace`), with their steps and fair steps, and a list of all the
  states (`Space.complete`).
- `StatePred.eval` and `PolicyFormula.formula`: conditions as predicates on
  states, and formulas as formulas of `Behaviour.lean`. `PolicyFormula.eval`
  computes the values of a formula at all the states at once, one pass over the
  pairs of states for each `always` or implication (`Space.box`); they are those of
  `formula` (`PolicyFormula.eval_eq`).

A policy claims, from the states where its condition `when` holds, either that a
formula holds, or that every fair run reaches a condition. `Policy.check` decides
the claim on the states of one aggregate: the formula `□ when → φ` at every
state, or no state of `stuckOf`, computed once for all the states, reachable from
a state where `when` holds. It is sound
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
- each policy of a lifecycle or of an arrow, checked on the states of one
  aggregate of the lifecycle or of the gluing;
- each policy of a published language on an entity type, checked on the states
  of one aggregate of the whole map, built once for each entity type: the
  families of stages of the lifecycles linked to the owner's, at most one per
  context and at most `maxFamilies` families;
- each arrow marked as asynchronous: it goes out of a published language into a
  consumer.
-/

namespace DDD

open Lean

/-! ## Stages -/

/-- The index of a name in a list. -/
def nameIx (names : List String) (s : String) : Option (Fin names.length) :=
  (List.finRange names.length).find? fun i => names.get i == s

/-- The steps of a list between absent (`none`) and the stages `Fin n`. -/
def stepsRel {n : ℕ} (steps : List (Option (Fin n) × Fin n × Bool)) (x y : Option (Fin n)) :
    Bool :=
  steps.any fun s => s.1 == x && some s.2.1 == y

/-- Absent and the stages `Fin n`, as a list. -/
def allStages (n : ℕ) : List (Option (Fin n)) := none :: (List.finRange n).map some

theorem mem_allStages {n : ℕ} (x : Option (Fin n)) : x ∈ allStages n := by
  cases x with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))

/-- For absent and each stage, the stages reachable from it along the steps. -/
def reachTable {n : ℕ} (steps : List (Option (Fin n) × Fin n × Bool)) :
    List (Option (Fin n) × List (Option (Fin n))) :=
  (allStages n).map fun x =>
    (x, (allStages n).filter fun y => (StateSpace.ofSteps (Option (Fin n)) (stepsRel steps)).le x y)

/-- The list paired with `x` in a list of pairs, empty when there is none. -/
def assocD {α β : Type} [DecidableEq α] : List (α × List β) → α → List β
  | [], _ => []
  | (k, v) :: l, x => if x = k then v else assocD l x

/-- In a list of keys paired with values computed from them, a key gives its value. -/
theorem assocD_map {α β : Type} [DecidableEq α] (f : α → List β) :
    ∀ (l : List α) (x : α), x ∈ l → assocD (l.map fun a => (a, f a)) x = f x
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, x, h => by
      by_cases hx : x = a
      · subst hx
        simp [assocD]
      · have hl : x ∈ l := (List.mem_cons.mp h).resolve_left hx
        simp only [List.map_cons, assocD, hx, if_false]
        exact assocD_map f l x hl

/-- A lifecycle with its stages resolved: the names of its stages, its steps as
pairs of stages, from a stage or from absent (`none`), with whether each is fair,
and for each event type the stages that a step emitting it enters. `reach` lists
the stages reachable from each, computed once from the steps. -/
structure Stages where
  names : List String
  steps : List (Option (Fin names.length) × Fin names.length × Bool)
  emits : List (String × Fin names.length)
  reach : List (Option (Fin names.length) × List (Option (Fin names.length))) := reachTable steps
  reach_eq : reach = reachTable steps := by rfl

namespace Stages

variable (st : Stages)

/-- The stages and absent. -/
abbrev T : Type := Option (Fin st.names.length)

/-- A step of the lifecycle. -/
def step (x y : st.T) : Bool := stepsRel st.steps x y

/-- A fair step of the lifecycle. -/
def fair (x y : st.T) : Bool := st.steps.any fun s => s.2.2 && s.1 == x && some s.2.1 == y

/-- The stages reachable from `x`, as listed. -/
def reachOf (x : st.T) : List st.T := assocD st.reach x

theorem mem_reachOf (x y : st.T) :
    y ∈ st.reachOf x ↔ (StateSpace.ofSteps st.T st.step).le x y = true := by
  have h : assocD (reachTable st.steps) x = (allStages st.names.length).filter
      fun y => (StateSpace.ofSteps (Option (Fin st.names.length)) (stepsRel st.steps)).le x y :=
    assocD_map _ _ x (mem_allStages x)
  unfold reachOf
  rw [st.reach_eq, h]
  simp only [List.mem_filter, mem_allStages, true_and]
  rfl

/-- The stages, ordered by reachability along the steps: the order of
`StateSpace.ofSteps`, read from the list `reach` (`space_le`). -/
def space : StateSpace where
  S := st.T
  le x y := decide (y ∈ st.reachOf x)
  refl x := decide_eq_true ((st.mem_reachOf x x).mpr ((StateSpace.ofSteps st.T st.step).refl x))
  trans x y z h₁ h₂ := by
    simp only [decide_eq_true_eq, mem_reachOf] at h₁ h₂ ⊢
    exact (StateSpace.ofSteps st.T st.step).trans _ _ _ h₁ h₂

theorem space_le (x y : st.T) :
    st.space.le x y = (StateSpace.ofSteps st.T st.step).le x y := by
  apply Bool.eq_iff_iff.mpr
  change decide (y ∈ st.reachOf x) = true ↔ _
  rw [decide_eq_true_iff, mem_reachOf]

/-- The name of a stage; none for absent. -/
def name : st.T → Option String
  | none => none
  | some i => some (st.names.get i)

/-- Absent and the stages, as a list. -/
def all : List st.T := allStages st.names.length

theorem mem_all (x : st.T) : x ∈ st.all := mem_allStages x

/-- An event type has occurred: the stage is at or after a stage that a step
emitting it enters. -/
def occurred (e : String) (x : st.space.S) : Bool :=
  st.emits.any fun d => d.1 == e && st.space.le (some d.2) x

/-- The steps reach every stage from absent. -/
def Reached : Prop := ∀ x : st.space.S, st.space.le none x = true

instance : Decidable st.Reached := by
  unfold Reached
  infer_instance

theorem step_le (x y : st.space.S) (h : st.step x y = true) : st.space.le x y = true := by
  rw [space_le]
  exact ofSteps_step_le x y h

/-- No step enters absent. -/
theorem step_none (x : st.T) : st.step x none = false := by
  simp only [step, stepsRel, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, reduceCtorEq,
    and_false, not_false_eq_true, implies_true]

/-- Absent is above no stage. -/
theorem le_none {x : st.space.S} (h : st.space.le x none = true) : x = none := by
  rw [space_le] at h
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

/-- The published stages of the stages of `r`, by position, computed once for a
map of stages. -/
def stageTable : List (Option (Fin p.st.names.length)) :=
  (List.finRange r.st.names.length).map fun j => (stageImage L T e p r j).toOption

/-- The published stage of a stage of `r`, read in a table of published stages;
absent goes to absent. -/
def stageOf (t : List (Option (Fin p.st.names.length))) : r.st.T → p.st.T
  | none => none
  | some j => t[j.val]?.join

/-- The published stages of the stages of `r`; absent goes to absent. -/
def stageMap : r.st.T → p.st.T := stageOf p r (stageTable L T e p r)

/-- The stages of `r` without a published stage, with the reason. -/
def stageErrors : List String :=
  (List.finRange r.st.names.length).filterMap fun j => match stageImage L T e p r j with
    | .error m => some m
    | .ok _ => none

/-- The map of stages, when it is monotone. -/
def stageMap? : Option (StateMap r.st.space p.st.space) :=
  let t := stageTable L T e p r
  if h : ∀ x y : r.st.space.S, r.st.space.le x y = true →
      p.st.space.le (stageOf p r t x) (stageOf p r t y) = true then
    some ⟨stageOf p r t, h⟩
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
consistent with the publication; and a list of all its states, on which the
checks and the reports compute. -/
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
  complete : ∀ x, x ∈ states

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
  complete := r.st.mem_all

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
  complete := fun ⟨(a, b), h⟩ => List.mem_flatMap.mpr ⟨a, G.owner.st.mem_all a,
    List.mem_filterMap.mpr ⟨b, G.consumer.st.mem_all b, dif_pos h⟩⟩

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
  complete := fun ⟨(a, b), h⟩ => List.mem_flatMap.mpr ⟨a, G.owner.st.mem_all a,
    List.mem_filterMap.mpr ⟨b, G.consumer.st.mem_all b, dif_pos h⟩⟩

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

/-- Values aligned with the states, read as `always`: at each state, whether the
values hold at every state reachable from it. -/
def box (v : List Bool) : List Bool :=
  sp.states.map fun x => (sp.states.zip v).all fun q => !sp.X.le x q.1 || q.2

theorem zip_map_self {α β : Type} (l : List α) (f : α → β) :
    l.zip (l.map f) = l.map fun y => (y, f y) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem zipWith_map_self {α β γ δ : Type} (h : β → γ → δ) (f : α → β) (g : α → γ) (l : List α) :
    List.zipWith h (l.map f) (l.map g) = l.map fun y => h (f y) (g y) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem box_map (f : sp.X.S → Bool) :
    sp.box (sp.states.map f) =
      sp.states.map fun x => decide (∀ y, sp.X.le x y = true → f y = true) := by
  unfold box
  rw [zip_map_self]
  refine List.map_congr_left fun x _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_map, List.all_eq_true]
  simp only [Function.comp_apply, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h y hy
    exact (h y (sp.complete y)).resolve_left (by rw [hy]; decide)
  · intro h y _
    cases hy : sp.X.le x y
    · exact Or.inl rfl
    · exact Or.inr (h y hy)

end Space

/-! ## The states of one aggregate of the whole map -/

/-- An arrow of the whole map between two lifecycles, given by their positions in
a list: the arrow of the document, the entity type of the published language, the
published stages, the owner's and the consumer's maps of stages to them, and
whether the consumer glues asynchronously. -/
structure Link (parts : List Resolved) where
  arrow : String
  entity : String
  owner : Fin parts.length
  consumer : Fin parts.length
  pl : Resolved
  f : StateMap (parts.get owner).st.space pl.st.space
  g : StateMap (parts.get consumer).st.space pl.st.space
  async : Bool

/-- The families of values, one from each list: the product of the lists. -/
def families : {n : ℕ} → {α : Fin n → Type} → (∀ i, List (α i)) → List (∀ i, α i)
  | 0, _, _ => [fun i => i.elim0]
  | _ + 1, _, l => (l 0).flatMap fun x => (families fun i => l i.succ).map fun r => Fin.cons x r

theorem mem_families : ∀ {n : ℕ} {α : Fin n → Type} {l : ∀ i, List (α i)} {x : ∀ i, α i},
    (∀ i, x i ∈ l i) → x ∈ families l
  | 0, _, _, x, _ => by
      simp only [families, List.mem_singleton]
      funext i
      exact i.elim0
  | _ + 1, _, _, x, h => List.mem_flatMap.mpr ⟨x 0, h 0, List.mem_map.mpr
      ⟨Fin.tail x, mem_families fun i => h i.succ, Fin.cons_self_tail x⟩⟩

namespace Link

variable (parts : List Resolved) (links : List (Link parts))

/-- The diagram of the lifecycles and the arrows between them. -/
def diagram : MapDiagram where
  C := Fin parts.length
  X i := (parts.get i).st.space
  E := Fin links.length
  P k := (links.get k).pl.st.space
  owner k := (links.get k).owner
  consumer k := (links.get k).consumer
  f k := (links.get k).f
  g k := (links.get k).g
  async k := (links.get k).async

/-- The group of the part `i`: the least position among the parts glued
synchronously to it, directly or through others. -/
def group (i : Fin parts.length) : Fin parts.length :=
  let sync := links.filter (!·.async)
  let grow (s : List (Fin parts.length)) := (s ++ sync.flatMap fun l =>
    if s.contains l.owner then [l.consumer] else if s.contains l.consumer then [l.owner]
    else []).eraseDups
  ((List.range parts.length).foldl (fun s _ => grow s) [i]).foldl
    (fun a b => if b.val < a.val then b else a) i

/-- The states of one aggregate of the whole map: the parts glued synchronously
move together, the others one at a time. -/
def space : Space :=
  let D := diagram parts links
  { X := D.space
    step := D.step (group parts links) fun i => (parts.get i).st.step
    fair := D.step (group parts links) fun i => (parts.get i).st.fair
    step_le := D.step_le fun i => (parts.get i).st.step_le
    parts := (List.finRange parts.length).map fun i =>
      ((parts.get i).context, (parts.get i).st.names, fun x => (parts.get i).st.name (x.1 i))
    events := (parts.flatMap fun r => r.st.emits.map (·.1)).eraseDups
    occurred := fun ev x => (List.finRange parts.length).any fun i =>
      (parts.get i).st.occurred ev (x.1 i)
    glued := !links.isEmpty
    consistent := fun x => (List.finRange links.length).all fun k =>
      decide ((D.f k).map (x.1 (D.owner k)) = (D.g k).map (x.1 (D.consumer k)))
    states := (families fun i => (parts.get i).st.all).filterMap fun x =>
      if h : ∀ k, D.agrees x k = true then some ⟨x, h⟩ else none
    complete := fun ⟨x, h⟩ => List.mem_filterMap.mpr
      ⟨x, mem_families fun i => (parts.get i).st.mem_all (x i), dif_pos h⟩ }

end Link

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

/-- The values of a formula, aligned with the states. -/
def eval (sp : Space) : PolicyFormula → List Bool
  | .always p => sp.box (sp.states.map (p.eval sp))
  | .tt => sp.states.map fun _ => true
  | .ff => sp.states.map fun _ => false
  | .and φ ψ => List.zipWith (· && ·) (φ.eval sp) (ψ.eval sp)
  | .or φ ψ => List.zipWith (· || ·) (φ.eval sp) (ψ.eval sp)
  | .imp φ ψ => sp.box (List.zipWith (fun a b => !a || b) (φ.eval sp) (ψ.eval sp))
  | .not φ => sp.box ((φ.eval sp).map (!·))

/-- The values are those of the formula at each state. -/
theorem eval_eq (sp : Space) : ∀ φ : PolicyFormula,
    φ.eval sp = sp.states.map (φ.formula sp).holds
  | .always p => by
      rw [eval, Space.box_map]
      rfl
  | .tt => rfl
  | .ff => rfl
  | .and φ ψ => by
      rw [eval, eval_eq sp φ, eval_eq sp ψ, Space.zipWith_map_self]
      rfl
  | .or φ ψ => by
      rw [eval, eval_eq sp φ, eval_eq sp ψ, Space.zipWith_map_self]
      rfl
  | .imp φ ψ => by
      rw [eval, eval_eq sp φ, eval_eq sp ψ, Space.zipWith_map_self, Space.box_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [formula, Formula.holds, Bool.or_eq_true, Bool.not_eq_true']
      refine decide_eq_decide.mpr (forall_congr' fun y => imp_congr_right fun _ => ?_)
      cases (φ.formula sp).holds y <;> simp
  | .not φ => by
      rw [eval, eval_eq sp φ, List.map_map, Space.box_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [formula, Formula.not, Formula.holds, Function.comp_apply]
      refine decide_eq_decide.mpr (forall_congr' fun y => imp_congr_right fun _ => ?_)
      cases (φ.formula sp).holds y <;> simp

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

/-- The values of the condition of a policy, read as `always`, aligned with the
states. -/
def whenAlways : List Bool := sp.box (sp.states.map (pol.when.eval sp))

/-- The check of a policy on the states of one aggregate: the formula holds at
every state from which the condition holds on; or no state of `stuckOf`, among
which fair runs may stay without reaching the claim, is reachable from a state
where the condition holds. -/
def check : Bool :=
  match pol.claim with
  | .holds φ => (List.zipWith (fun a b => !a || b) (pol.whenAlways sp) (φ.eval sp)).all id
  | .inevitably p =>
      let G := stuckOf sp.states sp.fair (p.eval sp)
      sp.states.all fun x => !pol.when.eval sp x || G.all fun y => !sp.X.le x y

/-- The problems of the conditions of a policy. -/
def problems : List String :=
  pol.when.problems sp ++ match pol.claim with
    | .holds φ => φ.problems sp
    | .inevitably p => p.problems sp

variable {sp pol}

/-- A policy whose check passes holds at every state of one aggregate. -/
theorem holds_of_check {φ : PolicyFormula} (hc : pol.claim = .holds φ) (h : pol.check sp = true) :
    ∀ x, (pol.formula sp φ).holds x = true := by
  simp only [check, hc, whenAlways] at h
  rw [PolicyFormula.eval_eq, Space.box_map, Space.zipWith_map_self, List.all_map,
    List.all_eq_true] at h
  intro x
  simp only [formula, Formula.holds, decide_eq_true_eq]
  intro y _ hy
  have := h y (sp.complete y)
  simp only [Function.comp_apply, id, Bool.or_eq_true, Bool.not_eq_true'] at this
  exact this.resolve_left (by simpa using hy)

/-- A liveness policy whose check passes: from every state where its condition
holds, every fair run reaches its claim. -/
theorem inevitably_of_check {p : StatePred} (hc : pol.claim = .inevitably p)
    (h : pol.check sp = true) :
    ∀ x, pol.when.eval sp x = true → Inevitably sp.step sp.fair (p.eval sp) x := by
  simp only [check, hc, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  intro x hx
  refine inevitably_of_stuckOf sp.step_le sp.complete fun y hy => ?_
  rcases h x (sp.complete x) with h | h
  · rw [hx] at h
    exact Bool.noConfusion h
  · exact h y hy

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
  | .holds φ => ((sp.states.zip ((pol.whenAlways sp).zip (φ.eval sp))).find? fun q =>
        q.2.1 && !q.2.2).map fun q =>
      (s!"the policy {pol.name} does not hold from the state {sp.describe q.1}, where its \
        condition holds from then on", [("state", sp.stateJson q.1)])
  | .inevitably p =>
      let G := stuckOf sp.states sp.fair (p.eval sp)
      (sp.states.find? fun x => pol.when.eval sp x && G.any fun y => sp.X.le x y).map fun x =>
      let rest := G.filter fun y => sp.X.le x y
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

/-- The maps of the stages of the owner `ro` and of the consumer `rc` to the
published stages `p` of the entity type `e`, along the publishing arrow `o` and
the arrow `a` out of the published language. -/
def stageMaps (o a : String × String × String × Translation) (e : String) (p ro rc : Resolved) :
    Except String (StateMap ro.st.space p.st.space × StateMap rc.st.space p.st.space) := do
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
  pure (f, g)

/-- The gluing of the owner of the source of the arrow `a` and of its target, at
the entity type `e` of the source. -/
def glue? (a : String × String × String × Translation) (e : String) : Except String Glued := do
  let some o := M.ownerArrow? a.2.1 | throw s!"{a.2.1} is not a published language"
  let p := M.plResolved a.2.1 e
  let some ro := M.resolved? o.2.2.1 (o.2.2.2.ent e)
    | throw s!"{o.2.2.1} declares no lifecycle of {o.2.2.2.ent e}"
  let some rc := M.resolved? a.2.2.1 (a.2.2.2.ent e)
    | throw s!"{a.2.2.1} declares no lifecycle of {a.2.2.2.ent e}"
  let (f, g) ← M.stageMaps o a e p ro rc
  pure ⟨ro, rc, p, f, g, M.asynchronous.contains a.1⟩

/-- The entity types of a context. -/
def entitiesOf (c : String) : List String :=
  ((M.certificate.schema? c).map (·.entities)).getD []

/-- The arrows of the whole map between lifecycles: for each arrow out of a
published language into a consumer and each entity type of the language whose
images in the owner and in the consumer have lifecycles, the arrow, the entity
type, and the context and root of the owner's and of the consumer's lifecycle. -/
def mapLinks : List (String × String × (String × String) × (String × String)) :=
  M.arrows.flatMap fun a =>
    if !M.isConsumer a then [] else
    match M.ownerArrow? a.2.1 with
    | none => []
    | some o => (M.entitiesOf a.2.1).filterMap fun e =>
      let own := (o.2.2.1, o.2.2.2.ent e)
      let con := (a.2.2.1, a.2.2.2.ent e)
      if (M.resolved? own.1 own.2).isSome && (M.resolved? con.1 con.2).isSome then
        some (a.1, e, own, con)
      else none

/-- The lifecycles linked to `start`, directly or through others, `start` first. -/
def linked (start : String × String) : List (String × String) :=
  let ls := M.mapLinks
  (List.range (ls.length + 1)).foldl (fun s _ => (s ++ ls.flatMap fun l =>
    if s.contains l.2.2.1 then [l.2.2.2] else if s.contains l.2.2.2 then [l.2.2.1]
    else []).eraseDups) [start]

/-- The arrow `l` of `mapLinks` between two of the lifecycles `parts`. -/
def link (parts : List Resolved) (l : String × String × (String × String) × (String × String)) :
    Except String (Link parts) := do
  let some a := M.arrows.find? (·.1 == l.1) | throw s!"{l.1} is not an arrow"
  let some o := M.ownerArrow? a.2.1 | throw s!"{a.2.1} is not a published language"
  let pos (cr : String × String) := (List.finRange parts.length).find? fun i =>
    (parts.get i).context == cr.1 && (parts.get i).root == cr.2
  let some i := pos l.2.2.1 | throw s!"{l.2.2.1.1} declares no lifecycle of {l.2.2.1.2}"
  let some j := pos l.2.2.2 | throw s!"{l.2.2.2.1} declares no lifecycle of {l.2.2.2.2}"
  let p := M.plResolved a.2.1 l.2.1
  let (f, g) ← M.stageMaps o a l.2.1 p (parts.get i) (parts.get j)
  pure ⟨a.1, l.2.1, i, j, p, f, g, M.asynchronous.contains a.1⟩

/-- The largest number of families of stages, one per lifecycle, that the check
of a policy over the whole map enumerates. -/
def maxFamilies : ℕ := 4096

/-- The states of one aggregate of the whole map that the entity type `e` of the
published language `p` belongs to: the lifecycles linked to the owner's root, at
most one per context, and the arrows between them. -/
def wholeSpace (p e : String) : Except String Space := do
  let some o := M.ownerArrow? p | throw s!"{p} is not a published language"
  unless (M.entitiesOf p).contains e do throw s!"{e} is not an entity type of {p}"
  let start := (o.2.2.1, o.2.2.2.ent e)
  if (M.resolved? start.1 start.2).isNone then
    throw s!"{start.1} declares no lifecycle of {start.2}"
  let comp := M.linked start
  let parts := comp.filterMap fun cr => M.resolved? cr.1 cr.2
  if let some c := (parts.map (·.context)).find? fun c =>
      (parts.filter (·.context == c)).length > 1 then
    throw s!"{c} has more than one lifecycle among those linked to {e} in {p}: \
      {", ".intercalate ((parts.filter (·.context == c)).map (·.root))}"
  let size := parts.foldl (fun n r => n * (r.st.names.length + 1)) 1
  if size > maxFamilies then
    throw s!"the lifecycles linked to {e} in {p} have {size} families of stages, more than \
      {maxFamilies}"
  match (M.mapLinks.filter fun l => comp.contains l.2.2.1).mapM (M.link parts) with
  | .error m => throw m
  | .ok links => pure (Link.space parts links)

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
    | [] => if pol.check sp then { context, arrow, describe, ok := true, problems := [] } else
      match pol.failure sp with
      | none => { context, arrow, describe, ok := false, problems := [] }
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
  let spaces := (M.languagePolicies.map fun (p, e, _) => (p, e)).eraseDups.map fun k =>
    (k, M.wholeSpace k.1 k.2)
  let whole := M.languagePolicies.map fun (p, e, pol) =>
    policyClaim s!"the policy {pol.name} of {e} in {p} holds over the whole map"
      (if (M.certificate.schema? p).isSome then some p else none) none
      [("context", .str p), ("entity", .str e), ("policy", .str pol.name)] pol
      ((spaces.lookup (p, e)).getD (M.wholeSpace p e))
  let async := M.asynchronous.map fun n =>
    let ok := (M.arrows.find? (·.1 == n)).any M.isConsumer
    { arrow := if (M.arrows.find? (·.1 == n)).isSome then some n else none, ok
      describe := s!"the arrow {n}, which glues asynchronously, goes out of a published \
        language into a consumer"
      problems := if ok then [] else [problemJson "asynchronousArrow" [("arrow", .str n)]
        s!"{n} is marked as asynchronous, but it does not go out of a published language into \
          a consumer"] }
  lifecycles ++ owners ++ consumers ++ policies ++ whole ++ async

end MapDoc

end DDD
