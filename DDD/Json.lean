import DDD.Data
import DDD.Literals
import Lean.Data.Json

/-!
# The exchange format

JSON for the deep data, shared with the Julia side. Every document carries a
format identifier: `formatVersion`, `csd-ddd/5`, is written, and the readers also
accept `csd-ddd/1` to `csd-ddd/4` (`readableFormats`), of which it is an
extension. Version 2 adds translations that send an attribute to a path ending in
conversions, arrows marked as publishing, event types, and the claims `keysKept`,
`agreement`, `conformance`, `normalForm`, `eventType` and `occurrence`; a reader of
version 1 refuses a document of version 2 instead of reporting its arrows as
invalid. Version 3 adds arrows marked as including (`includes`): the target of
such an arrow holds the declarations of its source without listing them
(`Includes.lean`), and a reader of version 2 refuses the document instead of
reporting the declarations it does not list as missing. Version 4 adds
lifecycles, arrows that glue asynchronously and policies (`Policies.lean`); a
reader of version 3 refuses the document instead of passing it without checking
them. Version 5 adds policies of published languages, checked over the whole map;
a reader of version 4 refuses the document instead of passing it without
checking them.

- Value types: `"int"`, `"decimal"`, `"string"`, `"date"`, `"uuid"`, `"bool"`,
  `"datetime"`, `"timestamp"`, `"time"`, `"duration"`, `{"named": n}` and
  `{"optional": t}`.
- The list of value types (`TypeList`): `name`, with `values` for an
  enumeration, `base` for a named type over a built-in, or `fields` (`name`,
  `type`) for a record; a table is an entry with `from`, `to` and `rows`, pairs
  of a value of the source and its image. Tables follow the types.
- Generators are named `Entity.name`; the entity type is the part before the
  first dot, so entity type names contain no dot.
- A schema: `entities`, `references` (`name`, `target`), `attributes` (`name`,
  `type`), `equations` (`source`, `lhs`, `rhs`), `aggregates` (`root`, `members`
  with `entity` and `owner`), `valueObjects`, `keys` (`entity`, `fields`, the
  names of generators out of the entity type) and `subtypes` (`entity`,
  `reference`, the name of the is-a reference). Lists keep their order.
- A translation: `entities` (`source`, `target`) and `generators` (`name`, `path`).
- An event type (`EventType`): `name`, `references` (`name`, `target`) and
  `attributes` (`name`, `type`).
- A context map (`MapDoc`): `valueTypes`, `contexts` (`name`, `schema`,
  `kernel`, `events`, the event types the context publishes, `lifecycles`, and
  `policies`, the policies of a published language over the whole map),
  `arrows` (`name`, `source`, `target`, `translation`, `publishes`, true when the
  source is a published language of the target, `includes`, true when the target
  holds the declarations of the source without listing them, `asynchronous`,
  true when the target, a consumer of a published language, glues with its owner
  asynchronously, and `policies`), and `routeEquations` (`lhs`, `rhs`, lists of
  arrow names). `publishes`, `includes` and `asynchronous` are false when absent.
- A lifecycle (`LifecycleDecl`): `root`, an entity type of the context;
  `attribute`, the name of an attribute of the root whose value type is finite
  and whose values are the stages, or absent for a lifecycle by presence, whose
  one stage is `present`; `steps` (`from`, a stage, or `null` for an entity
  created at `to`; `to`; `fair`, false when absent; `emits`, the names of the
  event types the step emits; and two notes that the readers ignore, `name`, the
  verb of the step, and `by`, who takes it); and `policies` over the stages of the
  root.
- A policy (`Policy`): `name`; `when`, a condition (`StatePred`), true when
  absent; and either `holds`, a formula (`PolicyFormula`), or `inevitably`, a
  condition. The policies of an arrow and those of a published language also
  name the `root`, an entity type of the published language. Conditions:
  `true`, `false`, `"consistent"`, `{"stage": context, "in": stages}`,
  `{"present": context}`, `{"occurred": event}`, `{"and": list}`, `{"or": list}`
  and `{"not": condition}`. Formulas:
  `true`, `false`, `{"always": condition}`, `{"and": list}`, `{"or": list}`,
  `{"implies": [formula, formula]}` and `{"not": formula}`.
- A finite state, relative to its schema: `entities` (`type`, `count`),
  `references` and `attributes` (`name`, `column`). Entities are numbered from 0.
  Attribute values are literals (`Lit`): JSON integers, strings, booleans and
  `null`; a JSON number that is not an integer is read as its decimal text.
  `FinState.fromJson` keeps the literals as written; `FinState.normalize` puts
  them in normal form (`DDD.Literals`), and the readers of certificates and of
  context map documents apply it.
- A homomorphism of finite states: `components` (`type`, `column`).
- Descriptions: an optional `doc`, a string, on a context, an arrow, an event
  type, an entry of the list of value types, a reference, an attribute and a
  field of a record; a schema's `entityDocs` maps the name of an entity type to
  its description. The readers ignore them, as every key not listed here, and the
  writers write none; `Examples/Exchange.lean` reads a map with descriptions as
  the same map without them.

`Schema.fromJson (Schema.toJson S) = .ok S` for every schema whose entity type
names contain no dot, and likewise for the other kinds; `Examples/Json.lean`
tests the round trips on the examples.
-/

namespace DDD

open Lean

/-- The format identifier of the documents. -/
def formatVersion : String := "csd-ddd/5"

/-- The format identifiers the readers accept. -/
def readableFormats : List String :=
  ["csd-ddd/1", "csd-ddd/2", "csd-ddd/3", "csd-ddd/4", "csd-ddd/5"]

/-! ## Value types and literals -/

def ValueType.toJson : ValueType → Json
  | .int => .str "int"
  | .decimal => .str "decimal"
  | .string => .str "string"
  | .date => .str "date"
  | .uuid => .str "uuid"
  | .bool => .str "bool"
  | .datetime => .str "datetime"
  | .timestamp => .str "timestamp"
  | .time => .str "time"
  | .duration => .str "duration"
  | .named n => Json.mkObj [("named", .str n)]
  | .optional v => Json.mkObj [("optional", v.toJson)]

partial def ValueType.fromJson : Json → Except String ValueType
  | .str "int" => pure .int
  | .str "decimal" => pure .decimal
  | .str "string" => pure .string
  | .str "date" => pure .date
  | .str "uuid" => pure .uuid
  | .str "bool" => pure .bool
  | .str "datetime" => pure .datetime
  | .str "timestamp" => pure .timestamp
  | .str "time" => pure .time
  | .str "duration" => pure .duration
  | .str s => throw s!"unknown value type {s}"
  | j => match j.getObjVal? "named", j.getObjVal? "optional" with
    | .ok n, _ => .named <$> n.getStr?
    | _, .ok t => .optional <$> ValueType.fromJson t
    | _, _ => throw s!"unknown value type {j.compress}"

instance : ToJson ValueType := ⟨ValueType.toJson⟩
instance : FromJson ValueType := ⟨ValueType.fromJson⟩

partial def Lit.toJson : Lit → Json
  | .int i => Lean.toJson i
  | .text s => .str s
  | .bool b => .bool b
  | .null => .null
  | .record fs => Json.mkObj (fs.map fun f => (f.1, f.2.toJson))

partial def Lit.fromJson : Json → Except String Lit
  | .str s => pure (.text s)
  | .bool b => pure (.bool b)
  | .null => pure .null
  | .num n => pure (if n.exponent == 0 then .int n.mantissa else .text (toString n))
  | .obj kvs => .record <$> (kvs.foldl (fun acc k v => acc ++ [(k, v)]) []).mapM fun f => do
      pure (f.1, ← Lit.fromJson f.2)
  | j => throw s!"not a literal: {j.compress}"

instance : ToJson Lit := ⟨Lit.toJson⟩
instance : FromJson Lit := ⟨Lit.fromJson⟩

def TypeList.toJson (L : TypeList) : Json := Json.arr ((L.decls.map fun (d : String × TypeDecl) =>
  match d.2 with
  | .enum vs => Json.mkObj [("name", .str d.1), ("values", Lean.toJson vs)]
  | .over b => Json.mkObj [("name", .str d.1), ("base", b.toJson)]
  | .record fs => Json.mkObj [("name", .str d.1), ("fields", Json.arr
      (fs.map fun (f : String × ValueType) =>
        Json.mkObj [("name", .str f.1), ("type", f.2.toJson)]).toArray)]) ++
  L.tables.map fun (t : Table) => Json.mkObj [("name", .str t.name), ("from", t.source.toJson),
    ("to", t.target.toJson),
    ("rows", Json.arr (t.rows.map fun (r : String × String) =>
      Json.arr #[.str r.1, .str r.2]).toArray)]).toArray

def TypeList.fromJson (j : Json) : Except String TypeList := do
  let a ← j.getArr?
  let mut decls : List (String × TypeDecl) := []
  let mut tables : List Table := []
  for d in a.toList do
    let name ← d.getObjValAs? String "name"
    if let .ok src := d.getObjVal? "from" then
      let rows ← (← d.getObjValAs? (List Json) "rows").mapM fun r => do
        match ← r.getArr? with
        | #[x, y] => pure (← x.getStr?, ← y.getStr?)
        | _ => throw s!"a row of the table {name} is not a pair"
      let source ← ValueType.fromJson src
      let target ← ValueType.fromJson (← d.getObjVal? "to")
      tables := tables ++ [({ name, source, target, rows } : Table)]
    else
      let decl ← match d.getObjValAs? (List String) "values", d.getObjVal? "base",
          d.getObjValAs? (List Json) "fields" with
        | .ok vs, _, _ => pure (TypeDecl.enum vs)
        | _, .ok b, _ => pure (TypeDecl.over (← ValueType.fromJson b))
        | _, _, .ok fs => TypeDecl.record <$> fs.mapM fun f => do
            let fname ← f.getObjValAs? String "name"
            let ftype ← ValueType.fromJson (← f.getObjVal? "type")
            pure (fname, ftype)
        | _, _, _ => throw s!"the value type {name} has no values, base or fields"
      decls := decls ++ [(name, decl)]
  pure { decls, tables }

/-! ## Names -/

/-- The name of a generator in the exchange format. -/
def genName (e n : String) : String := e ++ "." ++ n

/-- The entity type and the name of a generator. -/
def splitGen (s : String) : Except String (String × String) :=
  match s.splitOn "." with
  | e :: n :: rest => pure (e, ".".intercalate (n :: rest))
  | _ => throw s!"generator name without an entity type: {s}"

/-! ## Schemas -/

def Schema.toJson (S : Schema) : Json := Json.mkObj [
  ("entities", Lean.toJson S.entities),
  ("references", Json.arr (S.refs.map fun r =>
    Json.mkObj [("name", .str (genName r.src r.name)), ("target", .str r.tgt)]).toArray),
  ("attributes", Json.arr (S.attrs.map fun a =>
    Json.mkObj [("name", .str (genName a.src a.name)), ("type", Lean.toJson a.tgt)]).toArray),
  ("equations", Json.arr (S.eqns.map fun q =>
    Json.mkObj [("source", .str q.src), ("lhs", Lean.toJson q.lhs),
      ("rhs", Lean.toJson q.rhs)]).toArray),
  ("aggregates", Json.arr (S.aggregates.map fun A =>
    Json.mkObj [("root", .str A.root), ("members", Json.arr (A.members.map fun m =>
      Json.mkObj [("entity", .str m.entity), ("owner", .str m.owner)]).toArray)]).toArray),
  ("valueObjects", Lean.toJson S.valueObjects),
  ("keys", Json.arr (S.keys.map fun k =>
    Json.mkObj [("entity", .str k.entity), ("fields", Lean.toJson k.fields)]).toArray),
  ("subtypes", Json.arr (S.subtypes.map fun s =>
    Json.mkObj [("entity", .str s.entity), ("reference", .str s.ref)]).toArray)]

/-- An optional list field: absent means empty. -/
def getList (j : Json) (key : String) : Except String (List Json) :=
  match j.getObjVal? key with
  | .ok v => do let a ← v.getArr?; pure a.toList
  | .error _ => pure []

def Schema.fromJson (j : Json) : Except String Schema := do
  let entities ← j.getObjValAs? (List String) "entities"
  let refs ← (← getList j "references").mapM fun r => do
    let (src, name) ← splitGen (← r.getObjValAs? String "name")
    let tgt ← r.getObjValAs? String "target"
    pure ({ name, src, tgt } : Ref)
  let attrs ← (← getList j "attributes").mapM fun a => do
    let (src, name) ← splitGen (← a.getObjValAs? String "name")
    let tgt ← a.getObjValAs? ValueType "type"
    pure ({ name, src, tgt } : Attr)
  let eqns ← (← getList j "equations").mapM fun q => do
    let src ← q.getObjValAs? String "source"
    let lhs ← q.getObjValAs? (List String) "lhs"
    let rhs ← q.getObjValAs? (List String) "rhs"
    pure ({ src, lhs, rhs } : Equation)
  let aggregates ← (← getList j "aggregates").mapM fun A => do
    let members ← (← getList A "members").mapM fun m => do
      let entity ← m.getObjValAs? String "entity"
      let owner ← m.getObjValAs? String "owner"
      pure ({ entity, owner } : Member)
    let root ← A.getObjValAs? String "root"
    pure ({ root, members } : Aggregate)
  let valueObjects ← (← getList j "valueObjects").mapM fun v => v.getStr?
  let keys ← (← getList j "keys").mapM fun k => do
    let entity ← k.getObjValAs? String "entity"
    let fields ← k.getObjValAs? (List String) "fields"
    pure ({ entity, fields } : Key)
  let subtypes ← (← getList j "subtypes").mapM fun s => do
    let entity ← s.getObjValAs? String "entity"
    let ref ← s.getObjValAs? String "reference"
    pure ({ entity, ref } : IsA)
  pure { entities, refs, attrs, eqns, aggregates, valueObjects, keys, subtypes }

instance : ToJson Schema := ⟨Schema.toJson⟩
instance : FromJson Schema := ⟨Schema.fromJson⟩

/-! ## Translations -/

def Translation.toJson (T : Translation) : Json := Json.mkObj [
  ("entities", Json.arr (T.entities.map fun p =>
    Json.mkObj [("source", .str p.1), ("target", .str p.2)]).toArray),
  ("generators", Json.arr (T.gens.map fun g =>
    Json.mkObj [("name", .str (genName g.src g.name)), ("path", Lean.toJson g.path)]).toArray)]

def Translation.fromJson (j : Json) : Except String Translation := do
  let entities ← (← getList j "entities").mapM fun p => do
    pure (← p.getObjValAs? String "source", ← p.getObjValAs? String "target")
  let gens ← (← getList j "generators").mapM fun g => do
    let (src, name) ← splitGen (← g.getObjValAs? String "name")
    let path ← g.getObjValAs? (List String) "path"
    pure ({ src, name, path } : GenImage)
  pure { entities, gens }

instance : ToJson Translation := ⟨Translation.toJson⟩
instance : FromJson Translation := ⟨Translation.fromJson⟩

/-! ## Event types -/

/-- An event type: its name, its references, each with a name and a target entity
type of the published language, and its attributes (`EventType.lean`). -/
structure EventType where
  name : String
  refs : List (String × String) := []
  attrs : List (String × ValueType) := []
deriving DecidableEq, Repr

def EventType.toJson (ev : EventType) : Json := Json.mkObj [
  ("name", .str ev.name),
  ("references", Json.arr (ev.refs.map fun r =>
    Json.mkObj [("name", .str r.1), ("target", .str r.2)]).toArray),
  ("attributes", Json.arr (ev.attrs.map fun a =>
    Json.mkObj [("name", .str a.1), ("type", Lean.toJson a.2)]).toArray)]

def EventType.fromJson (j : Json) : Except String EventType := do
  let name ← j.getObjValAs? String "name"
  let refs ← (← getList j "references").mapM fun r => do
    pure (← r.getObjValAs? String "name", ← r.getObjValAs? String "target")
  let attrs ← (← getList j "attributes").mapM fun a => do
    pure (← a.getObjValAs? String "name", ← ValueType.fromJson (← a.getObjVal? "type"))
  pure { name, refs, attrs }

/-! ## Lifecycles and policies -/

/-- A step of a declared lifecycle: from a stage, or from absent (`none`), to a
stage; whether it is fair, a step that the infrastructure guarantees; and the
event types it emits. -/
structure StepDecl where
  source : Option String
  target : String
  fair : Bool := false
  emits : List String := []
deriving DecidableEq, Repr

/-- A condition on a state of one aggregate: the stage of the part of a context,
its presence, an event type that has occurred, the consistency of a consumer's
view with the publication, and the Boolean connectives. -/
inductive StatePred where
  | tt
  | ff
  | stage (context : String) (stages : List String)
  | present (context : String)
  | occurred (event : String)
  | consistent
  | and (p q : StatePred)
  | or (p q : StatePred)
  | not (p : StatePred)
deriving DecidableEq, Repr

/-- A formula of the language of `Behaviour.lean` over the states of one
aggregate, whose atoms are the conditions that hold from a state on. -/
inductive PolicyFormula where
  | always (p : StatePred)
  | tt
  | ff
  | and (φ ψ : PolicyFormula)
  | or (φ ψ : PolicyFormula)
  | imp (φ ψ : PolicyFormula)
  | not (φ : PolicyFormula)
deriving DecidableEq, Repr

/-- What a policy claims: a formula that holds, or a condition that every fair run
reaches. -/
inductive PolicyClaim where
  | holds (φ : PolicyFormula)
  | inevitably (p : StatePred)
deriving DecidableEq, Repr

/-- A policy: its name, the condition from which it applies, and its claim. -/
structure Policy where
  name : String
  when : StatePred := .tt
  claim : PolicyClaim
deriving DecidableEq, Repr

/-- A lifecycle of a root: the attribute whose values are its stages, or `none`
for a lifecycle by presence, its steps, and its policies. -/
structure LifecycleDecl where
  root : String
  attr : Option String := none
  steps : List StepDecl := []
  policies : List Policy := []
deriving DecidableEq, Repr

def StepDecl.toJson (d : StepDecl) : Json := Json.mkObj [
  ("from", match d.source with
    | some s => .str s
    | none => .null),
  ("to", .str d.target), ("fair", .bool d.fair), ("emits", Lean.toJson d.emits)]

def StepDecl.fromJson (j : Json) : Except String StepDecl := do
  let source ← match j.getObjVal? "from" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> v.getStr?
  let target ← j.getObjValAs? String "to"
  let fair := (j.getObjValAs? Bool "fair").toOption.getD false
  let emits := (j.getObjValAs? (List String) "emits").toOption.getD []
  pure { source, target, fair, emits }

/-- A conjunction or a disjunction of a list, as nested binary ones. -/
def StatePred.ofList (unit : StatePred) (op : StatePred → StatePred → StatePred) :
    List StatePred → StatePred
  | [] => unit
  | [p] => p
  | p :: ps => op p (ofList unit op ps)

def StatePred.toJson : StatePred → Json
  | .tt => .bool true
  | .ff => .bool false
  | .stage c ss => Json.mkObj [("stage", .str c), ("in", Lean.toJson ss)]
  | .present c => Json.mkObj [("present", .str c)]
  | .occurred e => Json.mkObj [("occurred", .str e)]
  | .consistent => .str "consistent"
  | .and p q => Json.mkObj [("and", Json.arr #[p.toJson, q.toJson])]
  | .or p q => Json.mkObj [("or", Json.arr #[p.toJson, q.toJson])]
  | .not p => Json.mkObj [("not", p.toJson)]

partial def StatePred.fromJson : Json → Except String StatePred
  | .bool true => pure .tt
  | .bool false => pure .ff
  | .str "consistent" => pure .consistent
  | j => match j.getObjVal? "stage", j.getObjVal? "present", j.getObjVal? "occurred",
      j.getObjValAs? (List Json) "and", j.getObjValAs? (List Json) "or", j.getObjVal? "not" with
    | .ok c, _, _, _, _, _ => do
      pure (.stage (← c.getStr?) (← j.getObjValAs? (List String) "in"))
    | _, .ok c, _, _, _, _ => .present <$> c.getStr?
    | _, _, .ok e, _, _, _ => .occurred <$> e.getStr?
    | _, _, _, .ok ps, _, _ => (StatePred.ofList .tt .and) <$> ps.mapM StatePred.fromJson
    | _, _, _, _, .ok ps, _ => (StatePred.ofList .ff .or) <$> ps.mapM StatePred.fromJson
    | _, _, _, _, _, .ok p => .not <$> StatePred.fromJson p
    | _, _, _, _, _, _ => throw s!"not a condition: {j.compress}"

/-- A conjunction or a disjunction of a list, as nested binary ones. -/
def PolicyFormula.ofList (unit : PolicyFormula)
    (op : PolicyFormula → PolicyFormula → PolicyFormula) : List PolicyFormula → PolicyFormula
  | [] => unit
  | [p] => p
  | p :: ps => op p (ofList unit op ps)

def PolicyFormula.toJson : PolicyFormula → Json
  | .always p => Json.mkObj [("always", p.toJson)]
  | .tt => .bool true
  | .ff => .bool false
  | .and φ ψ => Json.mkObj [("and", Json.arr #[φ.toJson, ψ.toJson])]
  | .or φ ψ => Json.mkObj [("or", Json.arr #[φ.toJson, ψ.toJson])]
  | .imp φ ψ => Json.mkObj [("implies", Json.arr #[φ.toJson, ψ.toJson])]
  | .not φ => Json.mkObj [("not", φ.toJson)]

partial def PolicyFormula.fromJson : Json → Except String PolicyFormula
  | .bool true => pure .tt
  | .bool false => pure .ff
  | j => match j.getObjVal? "always", j.getObjValAs? (List Json) "and",
      j.getObjValAs? (List Json) "or", j.getObjValAs? (List Json) "implies", j.getObjVal? "not" with
    | .ok p, _, _, _, _ => .always <$> StatePred.fromJson p
    | _, .ok ps, _, _, _ => (PolicyFormula.ofList .tt .and) <$> ps.mapM PolicyFormula.fromJson
    | _, _, .ok ps, _, _ => (PolicyFormula.ofList .ff .or) <$> ps.mapM PolicyFormula.fromJson
    | _, _, _, .ok [φ, ψ], _ => do
      pure (.imp (← PolicyFormula.fromJson φ) (← PolicyFormula.fromJson ψ))
    | _, _, _, _, .ok φ => .not <$> PolicyFormula.fromJson φ
    | _, _, _, _, _ => throw s!"not a formula: {j.compress}"

/-- A policy, with the fields that precede its own (the root of a policy of an
arrow). -/
def Policy.toJson (pol : Policy) (pre : List (String × Json) := []) : Json :=
  Json.mkObj ([("name", .str pol.name)] ++ pre ++
    (if pol.when = .tt then [] else [("when", pol.when.toJson)]) ++
    match pol.claim with
    | .holds φ => [("holds", φ.toJson)]
    | .inevitably p => [("inevitably", p.toJson)])

def Policy.fromJson (j : Json) : Except String Policy := do
  let name ← j.getObjValAs? String "name"
  let when ← match j.getObjVal? "when" with
    | .ok w => StatePred.fromJson w
    | .error _ => pure .tt
  let claim ← match j.getObjVal? "holds", j.getObjVal? "inevitably" with
    | .ok φ, _ => .holds <$> PolicyFormula.fromJson φ
    | _, .ok p => .inevitably <$> StatePred.fromJson p
    | _, _ => throw s!"the policy {name} has neither holds nor inevitably"
  pure { name, when, claim }

def LifecycleDecl.toJson (d : LifecycleDecl) : Json := Json.mkObj ([("root", .str d.root)] ++
  (match d.attr with
    | some a => [("attribute", .str a)]
    | none => []) ++
  [("steps", Json.arr (d.steps.map StepDecl.toJson).toArray),
   ("policies", Json.arr (d.policies.map (·.toJson)).toArray)])

def LifecycleDecl.fromJson (j : Json) : Except String LifecycleDecl := do
  let root ← j.getObjValAs? String "root"
  let attr ← match j.getObjVal? "attribute" with
    | .ok .null | .error _ => pure none
    | .ok v => some <$> v.getStr?
  let steps ← (← getList j "steps").mapM StepDecl.fromJson
  let policies ← (← getList j "policies").mapM Policy.fromJson
  pure { root, attr, steps, policies }

/-! ## Context maps -/

/-- A context map as data: the list of value types, contexts with their schemas
and kernel flags, named arrows with their translations, the names of the arrows
whose source is a published language of their target, the names of the arrows
whose target holds the declarations of their source without listing them, the
lifecycles of the contexts, the names of the arrows along which a consumer glues
asynchronously, the policies of arrows and of published languages, and equations
between routes, as lists of arrow names. The schema of a context is its own declarations;
`MapDoc.fullSchema` adds those it includes. -/
structure MapDoc where
  valueTypes : TypeList := {}
  contexts : List (String × Schema × Bool)
  arrows : List (String × String × String × Translation)
  published : List String := []
  /-- The arrows that include their source in their target (`Includes.lean`). -/
  included : List String := []
  /-- The event types the contexts publish, each with the name of its context. -/
  events : List (String × EventType) := []
  /-- The lifecycles, each with the name of its context. -/
  lifecycles : List (String × LifecycleDecl) := []
  /-- The arrows along which a consumer glues with the owner asynchronously. -/
  asynchronous : List String := []
  /-- The policies of arrows, each with the name of its arrow and its root. -/
  policies : List (String × String × Policy) := []
  /-- The policies of published languages over the whole map, each with the name
  of its published language and its root. -/
  languagePolicies : List (String × String × Policy) := []
  routeEqns : List (List String × List String) := []
deriving DecidableEq

def MapDoc.toJson (M : MapDoc) : Json := Json.mkObj [
  ("format", .str formatVersion), ("kind", .str "map"),
  ("valueTypes", M.valueTypes.toJson),
  ("contexts", Json.arr (M.contexts.map fun c =>
    Json.mkObj [("name", .str c.1), ("schema", c.2.1.toJson), ("kernel", .bool c.2.2),
      ("events", Json.arr ((M.events.filter fun e => e.1 == c.1).map
        (·.2.toJson)).toArray),
      ("lifecycles", Json.arr ((M.lifecycles.filter fun l => l.1 == c.1).map
        (·.2.toJson)).toArray),
      ("policies", Json.arr ((M.languagePolicies.filter fun p => p.1 == c.1).map fun p =>
        p.2.2.toJson [("root", .str p.2.1)]).toArray)]).toArray),
  ("arrows", Json.arr (M.arrows.map fun a =>
    Json.mkObj [("name", .str a.1), ("source", .str a.2.1), ("target", .str a.2.2.1),
      ("translation", a.2.2.2.toJson), ("publishes", .bool (M.published.contains a.1)),
      ("includes", .bool (M.included.contains a.1)),
      ("asynchronous", .bool (M.asynchronous.contains a.1)),
      ("policies", Json.arr ((M.policies.filter fun p => p.1 == a.1).map fun p =>
        p.2.2.toJson [("root", .str p.2.1)]).toArray)]).toArray),
  ("routeEquations", Json.arr (M.routeEqns.map fun e =>
    Json.mkObj [("lhs", Lean.toJson e.1), ("rhs", Lean.toJson e.2)]).toArray)]

def MapDoc.fromJson (j : Json) : Except String MapDoc := do
  let valueTypes ← match j.getObjVal? "valueTypes" with
    | .ok v => TypeList.fromJson v
    | .error _ => pure {}
  let contexts ← (← getList j "contexts").mapM fun c => do
    pure (← c.getObjValAs? String "name", ← Schema.fromJson (← c.getObjVal? "schema"),
      (c.getObjValAs? Bool "kernel").toOption.getD false)
  let arrows ← (← getList j "arrows").mapM fun a => do
    pure (← a.getObjValAs? String "name", ← a.getObjValAs? String "source",
      ← a.getObjValAs? String "target", ← Translation.fromJson (← a.getObjVal? "translation"))
  let marked (key : String) := arrows.filterMap fun a =>
    if (j.getObjValD "arrows").getArr?.toOption.getD #[] |>.any fun x =>
      (x.getObjValAs? String "name").toOption == some a.1 &&
        (x.getObjValAs? Bool key).toOption.getD false
    then some a.1 else none
  let published := marked "publishes"
  let included := marked "includes"
  let asynchronous := marked "asynchronous"
  let events ← (← getList j "contexts").mapM fun c => do
    let n ← c.getObjValAs? String "name"
    (← getList c "events").mapM fun e => do pure (n, ← EventType.fromJson e)
  let lifecycles ← (← getList j "contexts").mapM fun c => do
    let n ← c.getObjValAs? String "name"
    (← getList c "lifecycles").mapM fun l => do pure (n, ← LifecycleDecl.fromJson l)
  let policies ← (← getList j "arrows").mapM fun a => do
    let n ← a.getObjValAs? String "name"
    (← getList a "policies").mapM fun p => do
      pure (n, ← p.getObjValAs? String "root", ← Policy.fromJson p)
  let languagePolicies ← (← getList j "contexts").mapM fun c => do
    let n ← c.getObjValAs? String "name"
    (← getList c "policies").mapM fun p => do
      pure (n, ← p.getObjValAs? String "root", ← Policy.fromJson p)
  let routeEqns ← (← getList j "routeEquations").mapM fun e => do
    pure (← e.getObjValAs? (List String) "lhs", ← e.getObjValAs? (List String) "rhs")
  pure { valueTypes, contexts, arrows, published, included, events := events.flatten,
         lifecycles := lifecycles.flatten, asynchronous, policies := policies.flatten,
         languagePolicies := languagePolicies.flatten, routeEqns }

/-! ## Finite states and homomorphisms -/

/-- The literals of the exchange format, at every value type. -/
abbrev LitK : ValueType → Type := fun _ => Lit

def FinState.toJson (X : FinState LitK) : Json := Json.mkObj [
  ("entities", Json.arr (X.sizes.map fun p =>
    Json.mkObj [("type", .str p.1), ("count", Lean.toJson p.2)]).toArray),
  ("references", Json.arr (X.refs.map fun c =>
    Json.mkObj [("name", .str (genName c.1.1 c.1.2)), ("column", Lean.toJson c.2)]).toArray),
  ("attributes", Json.arr (X.attrs.map fun c =>
    Json.mkObj [("name", .str (genName c.1.1 c.1.2)),
      ("column", Json.arr (c.2.map fun x => Lean.toJson x.2).toArray)]).toArray)]

/-- A finite state of `S`, read from JSON; each attribute value is given the value
type that `S` declares for its attribute. -/
def FinState.fromJson (S : Schema) (j : Json) : Except String (FinState LitK) := do
  let sizes ← (← getList j "entities").mapM fun p => do
    pure (← p.getObjValAs? String "type", ← p.getObjValAs? Nat "count")
  let refs ← (← getList j "references").mapM fun c => do
    pure (← splitGen (← c.getObjValAs? String "name"), ← c.getObjValAs? (List Nat) "column")
  let attrs ← (← getList j "attributes").mapM fun c => do
    let (e, n) ← splitGen (← c.getObjValAs? String "name")
    let some a := S.attr? e n | throw s!"no attribute {genName e n} in the schema"
    let col ← (← getList c "column").mapM fun x => do
      let l : Lit ← fromJson? x
      pure (⟨a.tgt, l⟩ : Σ v, LitK v)
    pure ((e, n), col)
  pure { sizes, refs, attrs }

/-- `X` with each literal in normal form for its value type, where it has one; a
literal that is not a value of its type is kept as written. -/
def FinState.normalize (L : TypeList) (X : FinState LitK) : FinState LitK :=
  { X with attrs := X.attrs.map fun c => (c.1, c.2.map fun x =>
      ⟨x.1, (L.normalize x.1 x.2).toOption.getD x.2⟩) }

/-- Every attribute value of `X` is a literal of its value type, in normal form. -/
def FinState.litsFit (L : TypeList) (X : FinState LitK) : Bool :=
  X.attrs.all fun c => c.2.all fun x => match L.normalize x.1 x.2 with
    | .ok l => l == x.2
    | .error _ => false

/-- A literal that is not a value of its type, or not in normal form: the
attribute, the number of the entity, the literal, its value type, and why. -/
structure LitProblem where
  attr : String × String
  entity : Nat
  lit : Lit
  type : ValueType
  message : String

/-- The literals of `X` that are not values of their types in normal form. -/
def FinState.litProblems (L : TypeList) (X : FinState LitK) : List LitProblem :=
  X.attrs.flatMap fun c => ((List.range c.2.length).zip c.2).filterMap fun (i, x) =>
    match L.normalize x.1 x.2 with
    | .ok l => if l == x.2 then none
      else some ⟨c.1, i, x.2, x.1,
        s!"{x.2.render} is not in normal form; it is written {l.render}"⟩
    | .error e => some ⟨c.1, i, x.2, x.1, e⟩

def FinHom.toJson (h : FinHom) : Json := Json.mkObj [
  ("components", Json.arr (h.comps.map fun c =>
    Json.mkObj [("type", .str c.1), ("column", Lean.toJson c.2)]).toArray)]

def FinHom.fromJson (j : Json) : Except String FinHom := do
  let comps ← (← getList j "components").mapM fun c => do
    pure (← c.getObjValAs? String "type", ← c.getObjValAs? (List Nat) "column")
  pure { comps }

end DDD
