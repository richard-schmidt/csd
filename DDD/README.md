# DDD

Bounded contexts as finitely presented categories, context maps as diagrams of
such categories, and the integration of contexts into larger systems.
Composability properties are stated either as theorems or as decidable checks.

[`docs/approach.md`](docs/approach.md) describes the approach in depth, with
figures. This note holds the plan, the status, the next steps and the
decisions.

## Two kinds of guarantee

- **General theorems** hold for all systems and are proved once, through
  universal properties. Noncomputable Mathlib constructions (`colimit`, `lan`)
  are acceptable here.
- **Per-model checks** run on one concrete system and must be decidable. Each
  check is a function returning `Bool`, with a soundness lemma
  `check x = true → P x` for the semantic property `P`.

## Structures

### Value types

A set of value types, `ValueType`: the built-ins `int`, `decimal`, `string`,
`date`, `uuid`, `bool`, `datetime` (a date and a time of day, without time
zone), `timestamp` (an instant), `time` (a time of day) and `duration` (an exact
length of time, without months or years); project-defined types `named n`; and
`optional v`, whose values are absent or a value of `v`. Schemas refer to value
types only, and translations leave them unchanged.

A model declares its project-defined types in one list, shared by all its
contexts (`TypeList`, `Literals.lean`): enumerations with their values, named
types over a built-in, records with their fields, and tables between finite
types (enumerations and `bool`), one row for each value of the source. A name
in the list means the same type in every context. The list is sound when names
are declared once and differ from the built-ins, enumerations have values and
none twice, bases are built-ins, records have fields, none twice and none named
`some` or `string`, of admitted types that are not records, and tables are
declared once, have a name that is not a built-in, a declared name or `some`,
finite source and target, and one row for each value of the source, to a value
of the target; it admits the built-ins, its names, and `optional v` for an
admitted `v` that is not optional.

The value types form a category whose arrows are conversions
(`ValueCat.lean`), each named and determined by its name at its source
(`TypeList.conv?`): the tables; coercions between a named type and its base,
both ways; the built-ins `timestamp → datetime`, `timestamp → date`,
`timestamp → time` (in UTC), `datetime → date`, `datetime → time` and
`int → decimal`; `string`, the normal form as text, out of every other type;
`some : v → optional v`; the lift of each conversion to the optional types;
and the fields of a record. Users write no functions. The category is
presented by these generators and a fixed list of equations
(`TypeList.Basic`): a coercion followed by its inverse is the identity, a path
of tables is the table it computes, `some` commutes with the lifts, the date
and the time of a timestamp go through its date and time or not, a coercion
followed by `string` is `string`, and each equation holds lifted. No other
equation is derived. A schema with conversions, `S.vcat L`, adds the
conversions out of its value types to its generators; it contains `S.cat` and
the category of value types `L.cat`, and translations extend to it as the
identity on value types (`Translation.vfunctor`).

Values are written as literals in the exchange format, and each value type has
one normal form per value: decimals without trailing zeros, timestamps in UTC
with `Z`, durations in days, hours, minutes and seconds, UUIDs in lower case,
records as JSON objects with their fields sorted by name and each in normal
form, and so on (`TypeList.normalize`). `TypeList.applyLit` applies a path of
conversions to a literal in normal form. The readers of certificates and of context map
documents put literals in normal form, so that equality of literals is equality
of values; a literal that does not parse as its type is a problem. Their
interpretation
`K : ValueType → Type` is a parameter of the state layer, fixed for an
integration, so all contexts share it; the general theorems hold for every `K`.
Per-model checks compare values, so they require decidable equality on every
`K v` that is equality of values. `Float` does not qualify: its equality is
IEEE equality, which is not reflexive on NaN. The examples use the
interpretation in `Examples/Values.lean`.

With conversions, an interpretation is a functor `I : L.cat ⥤ Type`
(`Interp`, `VStates.lean`): it gives each value type a set `I.K v` and each
conversion a function, and satisfies the equations. `Interp.RecordsAreProducts`
is the condition that it sends records to the products of their fields; the
theorems hold without it. A state with conversions is a functor out of
`S.vcat L` that agrees with `I` on the value types. In a well-formed schema,
restriction to `S.cat` is an equivalence between these states and the
attributed states with values in `I.K` (`VState.equivalence`): a conversion of
an attribute value is determined by the value. The results on attributed states
hold for states with conversions through it: limits and colimits, `Δ_T`, `Σ_T`
and its condition, and data gluing.

Path equality in `S.vcat L` (`ConvNF.lean`) splits a path at the first value
type: the part in `S` goes to `Schema.pathEq`, and the conversions to a normal
form computed by rewriting with the equations of `Basic`, left to right
(`TypeList.nf`). Two paths with the same normal form are equal
(`pathEqV_sound`). For a sound list of value types, two equal paths of
conversions have the same normal form (`convEq_iff`, `ConvComplete.lean`), so
`pathEqV` decides path equality in `S.vcat L` out of a value type, and in free
and in acyclic schemas (`pathEqV_iff_of_free`, `pathEqV_iff_of_acyclic`).
Finite states evaluate paths with conversions through an interpretation
(`FinState.evalV`, `VData.lean`).

The literals with `TypeList.convLit` form an interpretation of a sound list
(`litInterp`, `LitInterp.lean`): the values of a type are the literals that fit
it (`Fits`), which include its literals in normal form (`fits_of_normalize`),
and the literals satisfy the equations of `Basic` (`applyLit_basic`). `applyLit`
computes this interpretation on paths (`applyLit_litInterp`), so paths that are
equal in `S.vcat L` give the same literal (`applyLit_eq_of_vPathEq`).

### Schemas

A schema (one per bounded context) is a presentation:

- entity types;
- references `r : e ⟶ e'` between entity types, named, with parallel references
  allowed;
- attributes `a : e ⟶ v` from an entity type to a value type;
- equations between parallel paths, possibly ending in an attribute;
- aggregate annotations: root entity types, and an ownership reference from
  each member to its root or to another member of its aggregate, so that the
  ownership references form a tree;
- value-object annotations: entity types identified by all their fields,
  attributes and references (an address is its street, its city and the
  customer it belongs to);
- keys: an entity type and some of its fields, which together identify its
  entities;
- subtypes: an entity type with an is-a reference to its supertype; the fields
  of the supertype are reached through it.

The schema category is the free category on the underlying quiver (`Paths`),
quotiented by the congruence generated by the equations (`Quotient`).

A state of a schema is a functor from the schema category to types that gives
each value type `v` a set with a specified bijection to `K v`. A morphism of
states is a natural transformation that commutes with these bijections, so it
is the identity on values. Morphisms can relabel entities but not values:
entities have an identity independent of their attributes, values do not.

Keys are conditions on states: two entities that agree on every field of a key
are equal, so a key is a family of fields that is jointly monic in every state.
A value object has the key of all its fields, and a subtype the key of its
is-a reference, which makes the subtype a subobject of its supertype
(`Schema.allKeys`). Optional and many-valued references are intermediate
entity types with keys: `{owner}` for at most one target, `{owner, item}` for a
set of targets. `Schema.State.Keys` is the condition, `FinState.checkKeys`
decides it on finite states (`toState_keys`), and `keyViolations` lists the
pairs of entities that break it.

Checks:

- well-formedness: unique names, equations between parallel paths,
  references from outside an aggregate target its root only, ownership
  references reach the root without a cycle, value objects have a field, keys
  name generators of their entity type, and subtypes have their is-a
  reference;
- path equality, decidable for free schemas (no equations) and for acyclic
  schemas (finitely many paths). Other schemas need a rewriting system,
  supplied as a certificate.

### Translations

A translation `T : S ⟶ S'` maps entity types to entity types, value types to
themselves, references to paths, attributes to paths to the same value type, and
each equation of `S` to an equation that holds in `S'`. The image of an attribute
may end in conversions (`Translation.VValid`, valid with conversions); without
them the translation is valid (`Translation.Valid`). A translation induces a
functor between the schema categories, with conversions when it converts. States
move along `T` by restriction `Δ_T` (precomposition), and along a translation
without conversions also by its adjoints `Σ_T` and `Π_T` (Kan extensions).

Inclusions send generators to generators injectively and are used for gluing.
General translations model anti-corruption layers. A translation that keeps entity
types apart and does not convert has a normal form when `checkNormalForm` passes
(`NormalForm.lean`): an inclusion into a definitional extension of its target,
which presents a category isomorphic to that of the target. Gluing and open schemas
apply to the normal form. A translation that converts has none.

`Translation.KeysKept` is the condition under which `Δ_T` sends states that
satisfy the keys of `S'` to states that satisfy the keys of `S` (`Keys.lean`).

| DDD relationship      | Structure                              |
|-----------------------|----------------------------------------|
| Conformist            | inclusion of the upstream schema       |
| Anti-corruption layer | translation                            |
| Shared kernel         | an inclusion of a common schema into each context that shares it |
| Published language    | a context, translated into its owner, which keeps its entity types apart and reaches roots only, and into each consumer |
| Separate ways         | coproduct                              |

Checks: translation validity, kept keys, the normal form.

### Context map

A functor `D : J ⥤ Cat`, with each context sent to its schema category with
conversions and each arrow to the functor of its translation. `J` is presented like a schema:
the free category on the arrows of the context map, quotiented by declared
equations between routes, which `D` must respect. A diamond whose two routes
deliver the same upstream concept is declared; one whose routes carry
different roles (a sold item and a search hit of the same variant) stays free,
with one reference per route. The example context map refines the map of
`Showcase/ContextMapNotifications.lean`: each context lies in one of its
domains, and each arrow refines one of its routes. `Reaches` is the order of
its domains, along which events are routed.

A downstream context sees only what its upstream publishes: a published
language is a context of `J`, translated into its owner and into each consumer.
The arrow into the owner keeps the entity types of the published language apart
and sends them to aggregate roots (`ContextMap.Publishes`); it may convert, as
when a published date is the date of an instant the owner records.

A context map document, the exchange form of a map, lists contexts and arrows by
name. It is a context map when it passes `MapDoc.check` (`MapCheck.lean`): the
claims about each context and each arrow, and the conditions on the map, which
are distinct names, arrows out of kernels that keep names, arrows marked as
publishing that satisfy `Publishes`, no cycle, and declared route equations that
hold.

An arrow of a document may be marked as including its source (`includes`,
`Includes.lean`): its target holds the declarations of the source without listing
them, as a conformist or a consumer holds a published language it does not
translate. The schema of a context is then its full schema
(`MapDoc.fullSchema`): the declarations of the contexts it includes, along such
arrows and through them, each once and without their aggregates, then its own.
Aggregates stay with the context that declares them, so the owner of a published
language that includes it holds its entity types as roots. The claims of the
document are about the full schemas; a declaration repeated from an included
context is declared twice, and an arrow that includes must be the empty
translation (`checkIncludes`, a condition of `csd-check` and of the report). The
published language is then listed once, in its own context, whatever the number
of its consumers.

Checks: declared composite translations agree; the conditions of a document.

### Integration

Lax integration is the default. It is the contravariant Grothendieck
construction of `D`, obtained in Mathlib as
`(Grothendieck (D ⋙ Cat.opFunctor))ᵒᵖ`. A reference from an entity type `x` in
a context `d` to an entity type `y` in an upstream context `u` is a morphism
`x ⟶ T y` in the schema of `d`, where `T` is the translation from `u` to `d`.
The projection to `Jᵒᵖ` is the dependency graph of the contexts.

- Theorem (lax non-interference): if no object of `J` has a non-identity
  endomorphism, every context embeds fully faithfully and injectively on
  objects. This covers every poset, so every context map without cycles.

The integration has a transport morphism `(d, T y) ⟶ (u, y)` for every object
`y` that a translation maps, so a rule on cross-context references is a rule on
translations. Since published languages contain roots only, every
cross-context reference targets a root: the aggregate rule holds in the
integration.

Strict integration is an explicit merge along the inclusions out of contexts
marked as kernels: the colimit of `D` restricted to those inclusions.
Anti-corruption layers, conformists and published languages stay lax. A shared
kernel is a context with an inclusion into each context that shares it.

- Theorem (bridge): the pushout of presentations along inclusions that keep
  names (union of the generators, identified along the kernel, and union of
  the equations) is a pushout in `Cat`. It is proved from the universal
  property: functors out of the glued schema category into any category
  correspond to pairs of functors that agree on the kernel.
- Check (strict non-interference): each leg into the merged schema is fully
  faithful. A merge can impose an equation of one context on another, so this
  check can fail. Names that clash outside the kernel are an error.
- Theorem (merge): the contexts linked by kernels form a component, and the
  union of their schemas is the colimit of `D` restricted to the component,
  when the members share names only through kernels (a decidable check along
  the list of members). The merged map has the component as one context, with
  each arrow into a member composed with the leg of the member.

### States across contexts

- Theorem (data gluing): the states of `B₁ ⊔_K B₂` correspond to pairs of
  states of `B₁` and `B₂` with equal restrictions to `K`. A glued state satisfies
  the keys of the two schemas exactly when its restrictions satisfy their keys.
- The closure (`Closure.lean`): the keys force some entities of a state to be
  equal, namely those that agree on a key, and then what they reference. A state
  is consistent when this identifies no two distinct values, which holds exactly
  when the state has a morphism into a state that satisfies the keys. The closure
  of a consistent state is its quotient, and the states that satisfy the keys are
  reflective in the consistent states. A merge of two states is the closure of
  their pushout: the pushout among the states that satisfy the keys when it is
  consistent, and otherwise no such state receives both. `FinState.closure`
  computes it on data (`ClosureData.lean`).
- Along the arrows that are not glued, two relations between a state of one
  context and a state of another, on a schema `P` that translates into both
  (`VStates.lean`). They agree on `P` when their restrictions to `P` are
  isomorphic (`Translation.Agree`). The second conforms to the first when there
  is a morphism from its restriction to that of the first
  (`Translation.Conforms`): each entity of `P` it holds is one the first holds,
  with the same values. With `P` a published language, a consumer that holds part
  of what the owner publishes conforms to it. A functor on the lax integration
  gives each arrow such a morphism; this reading is not proved.

Attributed states (values pinned to `K`) do not form a plain functor category,
which has three consequences:

- Mathlib's pointwise limits and colimits in `C ⥤ Type` do not apply directly.
  The pointwise coproduct of two states has `K v ⊔ K v` at a value type `v`, so
  it is not a state. Limits and colimits are constructed with values fixed, and
  their universal properties are proved (`StateLimits.lean`): colimits are
  pointwise at entity types, limits are compatible families with one profile,
  and connected limits and colimits are pointwise.
- `Σ_T` is not a plain left Kan extension. If the target schema has an
  attribute path from a translated entity type that the source schema lacks,
  the Kan extension adds formal values instead of taking them from `K`. `Δ_T`
  is unaffected. On attributed states, `Σ_T` exists exactly when `T` neither
  adds nor identifies such paths (`StateSigma.lean`).
- The data gluing theorem is proved for entity-only states from the universal
  property in `Cat`, and again for attributed states.

The library gives each value type a set with a specified bijection to `K v`,
and morphisms commute with the bijections, so reading an attribute value is a
function application. The alternative, states over a fixed object built from
`K`, gets colimits from Mathlib's `Over`, but a state then carries value slots
that may repeat a value.

### Event types

An event type is structure (`EventType.lean`): a name, references to entity types
of a published language, and attributes. Over the published language `P` it is the
event schema, `P` with one more entity type, an aggregate of its own and, when the
event type has a field, a value object, so that an occurrence is identified by all
its fields and its references go to roots. An occurrence is dynamics: an entity for each reference and a value for
each attribute. Over a state of `P` it is that state with one entity of the event
type, a state of the event schema; states do not store occurrences. A context,
owner or consumer, sees the published language through its translation, as the
restriction of its state, and an occurrence is checked against that view: its
references then name entities of the context. An occurrence with a dangling
reference is refused. Services emit occurrences as events of the context of the
published language, which reach its owner and its consumers along the routes of
`J` (`Events.lean`).

### Open systems

Structured cospans `I ⟶ S ⟵ O` of schemas, whose interfaces are included by
inclusions that keep names, and composition by pushout (`Open.lean`). Kernels are
such interfaces. A published language is one when its owner includes it and the
translation into the consumer has a normal form: the owner and the extension of the
consumer then compose along it (`Examples/NormalForm.lean`). A published language
whose translation into its owner converts is not an interface. `Production/Wiring.lean`
composes machines by wiring; a machine on an open schema has a finite state of
its schema and the interfaces as its box, and the serial wiring of two such
machines is a machine on the composite (`OpenMachine.lean`). Events carry routes
of `J` and project to the `Svc` events of the Showcase map (`Events.lean`).

### Aggregates

The aggregate is the unit of consistency of a step (`Aggregates.lean`). The
schema of an aggregate has its entity types with their generators, and the
entity types its references reach outside it as identities with no generators.
An equation is internal to an aggregate when its two sides are paths of the
aggregate schema; the others are the rules across aggregates. A state of a
context is a family of aggregate states that agree on the identities and the
values and satisfy the rules across aggregates. A machine per aggregate checks
a step against its own schema; the context runs them side by side and reports
the rules across aggregates that the glued state breaks
(`AggregateMachine.lean`).

## Two embeddings

- Deep embedding: schemas, translations and gluing data as finite structures
  with decidable equality. Computable, serialisable with `Lean.Json`, and
  checked with `decide`. This is the exchange format with the Julia side.
- Shallow embedding: `Schema.cat`, built from `Paths` and `Quotient`, with
  Mathlib's `Grothendieck`, `HasColimits Cat` and Kan extensions. General
  theorems are stated here.
- The soundness lemmas of the checkers connect the two.

`decide` is checked by the kernel and is used for the examples; `decide +kernel`
leaves out the evaluation by the elaborator and is used for the larger checks.
`native_decide` and `csd-check` (`cli/CsdCheck.lean`, compiled to native code)
trust the compiler; they are used for large certificates, and each use is
marked.

## Julia

The Julia code lives in `julia/` in this repository (phase 4). Catlab
computes; Lean checks.

- A schema is stored as an acset on a schema of schemas (entity types,
  references, attributes, with their names) together with its equations,
  aggregates, value objects, keys and subtypes. Gluing schemas is an acset
  pushout and a union of equations, keys and subtypes. Names that two sides share outside a kernel are qualified with
  the context name first.
- Finite states are columns per generator, as in `DDD/Data.lean`. Homomorphism
  search comes from Catlab, on the acsets of the states. Restriction follows
  the image path of each generator and applies the conversions at its end, as
  `FinState.vrestrictLit` does; Catlab's data migration does not accept acsets
  whose schema is built at run time.
- Owner and consumer on a published language: the run compares the restrictions
  of a state of Orders and a state of Payments (claim `agreement`), and searches
  a homomorphism from the restriction of a smaller state of Payments (claim
  `conformance`).
- Output is JSON: schemas, states, and certificates of claims about them. The
  list of value types of the map is passed on to the certificate as it is, and
  literals as they are written; Lean puts them in normal form when it reads the
  certificate.
- Conversions act on literals in normal form as `TypeList.applyLit` does
  (`conv`, `apply_lit`): the certificate claims the result of each conversion
  listed in the workspace, and Lean checks it. Equal paths with conversions are
  passed on as claims; Lean decides them.
- Catlab is pinned to 0.16.20: the pushout of acsets fails in 0.17.6.

The JSON format is versioned and covered by round-trip tests. Julia output is
untrusted; correctness rests on the Lean checkers and their soundness lemmas.

## Layout

```
DDD/
  Values.lean        value types
  Literals.lean      literals, the list of value types, normal forms
  Schema.lean        presentations, well-formedness
  Semantics.lean     quiver, Paths, Quotient, Schema.cat
  PathEq.lean        path equality for free and acyclic schemas
  Translation.lean   translations, validity, induced functor, Δ
  Compose.lean       composite translations, equality of induced functors
  Glue.lean          pushouts of presentations, bridge theorem, strict
                     non-interference
  ContextMap.lean    J, D : J ⥤ Cat to the categories with conversions, lax
                     integration, strict integration along kernels
  Union.lean         unions of schemas, the covering theorem
  Merge.lean         components, their colimit, the merged map
  States.lean        states, migrations, gluing
  StateLimits.lean   limits and colimits of attributed states
  StateSigma.lean    Σ on attributed states, the condition for it
  Closure.lean       the closure of a state under its keys, reflection, merges,
                     Σ on states that satisfy the keys, limits and keys
  ClosureData.lean   the closure and the sum of finite states, merges by keys
                     on data
  Open.lean          open schemas, their composition and its laws
  Rename.lean        qualified names, isomorphisms of open schemas
  NormalForm.lean    the normal form of a translation: an inclusion into a
                     definitional extension of its target
  OpenMachine.lean   machines on open schemas, serial wiring
  EventType.lean     event types over a published language, occurrences, their
                     check against the view of a context
  Events.lean        services and events along the routes of J, the emission of
                     occurrences
  Aggregates.lean    aggregate schemas, the rules across aggregates,
                     consistency as gluing
  AggregateMachine.lean
                     violations, a machine per aggregate, the report of the
                     context
  Behaviour.lean     abstract state spaces, formulas with Kripke semantics and
                     types of entities, the asynchronous and the synchronous
                     gluing of an owner and a consumer, families of aggregates
  Lifecycle.lean     lifecycles of roots read from finite states, presence
                     along translations, gluings from data states, the
                     occurrences of an event type
  Steps.lean         the order that a step relation on a finite type
                     generates, computed by rounds
  Runs.lean          runs of a step relation, strong fairness, inevitability,
                     its check on a finite space, delays, liveness per
                     aggregate
  MapSpace.lean      the diagram of the parts of a whole map, its lax limit,
                     restrictions to arrows, steps by synchronous groups,
                     transport of formulas, published languages with several
                     consumers
  KripkeJoyal.lean   truth values of the presheaves on a preorder, the
                     interpretation of formulas by the operations of the
                     topos, the Kripke–Joyal theorem for Formula.holds
  Beth.lean          the tree of runs, the bar topology of a set of runs,
                     Beth forcing and the sheaf interpretation, inevitability
                     at a root
  Data.lean          finite states, keys, homomorphisms and restriction as
                     data
  Keys.lean          keys through restriction and gluing, of attributed states
                     and of states with conversions
  ValueCat.lean      conversions, their equations, the category of value
                     types, schemas with conversions, translations valid with
                     conversions
  VStates.lean       interpretations, states with conversions, the
                     equivalence with attributed states and what it carries,
                     agreement and conformance on a shared schema
  ConvNF.lean        normal forms of conversions, path equality with
                     conversions
  ConvComplete.lean  completeness of the normal forms; pathEqV decides path
                     equality with conversions
  LitInterp.lean     the literals as an interpretation of the value types
  VCompose.lean      composite translations with conversions, equality of
                     their functors
  VData.lean         finite states evaluated through conversions, restriction
                     along translations that convert
  LitData.lean       finite states of literals in the literal interpretation,
                     restriction, agreement and conformance on literals
  Json.lean          the exchange format csd-ddd/5
  Includes.lean      arrows that include their source: the full schema of a
                     context
  Certificate.lean   certificates, their checks and soundness
  Problems.lean      the failures of the checks of schemas and translations
  Report.lean        reports of certificates, the claims of a context map
                     document
  Policies.lean      lifecycles, stage maps, gluings, the whole map and
                     policies of a context map document, their checks per
                     aggregate
  MapCheck.lean      the conditions on a context map document, the context map
                     of a document that passes, its report
  Examples/          Values, Literals, Catalog, Orders, Payments, Shipping,
                     Integration, Gluing, Routes, Structure, Conversions,
                     Exchange, Merge, Sigma, Closure, Open, Events, NormalForm,
                     Problems, Includes, Behaviour, OrderLifecycle, Liveness,
                     WholeMap, Shippers
  docs/              approach.md, its figures, and figures.py, which draws them
cli/                 csd-check, a native executable (lake exe csd-check), and
                     csd-export, run with lake env lean --run;
                     android-test.md and measure_check.py, a test run of
                     csd-check on Android under Termux; test/, the example
                     map, the broken map, the map with policies over the
                     whole map and the check of the reports of csd-check
julia/               Catlab side: src/CsdDDD.jl, run.jl, test/, data/, out/
```

The core modules share the namespace `DDD`, with the operations on schemas in
`DDD.Schema`; each example module has its own namespace. `sorry` is allowed in
this library.

## Relation to existing modules

- `wip/DDD.lean`: `System` is the state category of the schema with one
  reference `Entity ⟶ Domain`, once morphisms carry the commuting condition.
- `Sketches/Domains.lean`: `System.domainGraph` is the projection of the lax
  integration onto `J`, with fields as unnamed references.
- `Showcase/ContextMapNotifications.lean`: the domains and routes that the
  example context map refines.
- `Production/Wiring.lean`: machines and their wiring. A machine on an open
  schema is one of its machines, and composing open schemas is its serial
  wiring. The aggregate machines of a context are its machines too, run one
  command at a time (`dispatch`) and wired into the context by a box morphism
  that shows the report.
- `Showcase/ContextMapNotifications.lean`: also the services and events that
  `Events.lean` refines to contexts.

## Roadmap

| Phase           | Content                                    | Exit criterion |
|-----------------|--------------------------------------------|----------------|
| 0. Setup        | library entry in `lakefile.toml`, this note | CI green |
| 1. Schemas      | Values, Schema, Semantics, PathEq          | Catalog and Orders schemas checked with `decide` |
| 2. Context map  | Translation, ContextMap                    | the four-context map as a functor; lax non-interference proved |
| 3. Gluing       | Glue, States, then attributed states       | Orders and Shipping glued along a Customer/Address kernel and checked; a failing kernel; bridge and data gluing proved, data gluing also for attributed states |
| 4. Julia        | JSON, Certificate, `csd-check`, `julia/`   | Julia reproduces phase 3 and Lean accepts its certificate |
| 5. Open systems | structured cospans, wiring, behaviour      | link to `Production` machines and `Svc` events |
| 6. Behaviour    | abstract state spaces, their internal language, gluing over a context map | item 18, a toy model; item 19, over schemas; item 20, along time |

## Status

Phase 0 is complete: library entry in `lakefile.toml` and this note, on branch
`claude/ddd-design`, CI green.

Phase 1 is complete, with no `sorry`:

1. `Values.lean`: `ValueType` (`int`, `decimal`, `string`, `date`, `uuid`).
   `Examples/Values.lean`: the interpretation `K` of the examples, with
   `DecidableEq` for every `K v`. `Decimal` replaces `Float`: finite decimals
   in lowest terms. `Date` is the number of days since 1970-01-01 in the
   proleptic Gregorian calendar, `Uuid` is `BitVec 128`.
2. `Schema.lean`: the deep presentation and `Schema.WellFormed`, decided by
   `checkWellFormed` (`checkWellFormed_iff`), so `decide` proves and refutes
   well-formedness.
3. `Semantics.lean`: `Schema.cat`, the quotient of `Paths` on the quiver of
   generators by the congruence of the equations. Every equation of a
   well-formed schema holds in it (`pathEq_of_mem_eqns`).
4. `PathEq.lean`: `Schema.PathEq`, decided by `pathEqFree` in free schemas and
   by `pathEqAcyclic` in acyclic ones (`pathEqFree_iff`, `pathEqAcyclic_iff`).
   Both are sound in every well-formed schema. `Acyclic` is decided by
   `checkAcyclic`.
5. `Examples/Catalog.lean` (free, with a cycle) and `Examples/Orders.lean`
   (acyclic, two equations, one ending in an attribute): well-formedness, path
   equalities and inequalities, and a schema that violates an aggregate
   boundary in each, checked with `decide`.

Phase 2 is complete, with no `sorry`:

1. `Translation.lean`: deep translations (images of entity types and of
   generators; unlisted ones keep their names, so an inclusion between
   schemas with the same names is the empty translation), `Translation.Valid`,
   decided by `checkValid` given a procedure for path equality in the target
   (`checkValid_iff`), the induced functor `S.cat ⥤ S'.cat`, which maps a path
   to the path of the images of its generators (`names_functorPath`) and value
   types to themselves, and restriction `Δ_T`.
2. `ContextMap.lean`: `ContextMap` (a schema per context, a valid translation
   per arrow), the diagram `D : Paths J ⥤ Cat`, the lax integration
   `(Grothendieck (D ⋙ Cat.opFunctor))ᵒᵖ` with the embedding of each context,
   references across contexts (`ref`) and the projection to `Jᵒᵖ`. Lax
   non-interference (`nonInterference`), with `endo_eq_id_of_rank` for maps
   without cycles.
3. `Examples/Payments.lean` (acyclic, one equation) and
   `Examples/Shipping.lean` (free, acyclic), checked with `decide`.
4. `Examples/Integration.lean`: the translations Catalog → Orders,
   Orders → Payments and Orders → Shipping, checked with `decide`, and one that
   breaks an equation and fails; the four-context map as a functor;
   non-interference for it; a refund in Payments referring to its order in
   Orders.

The check that declared composite translations agree is vacuous for this map,
which is a tree; the decision review settles how `J` treats diamonds.

Phase 3 is complete, with no `sorry`:

1. `Glue.lean`: `Schema.glue`, the pushout of presentations along inclusions
   that keep names (the union of the generators, identified along the kernel,
   and the union of the equations); `Gluable` with `checkGluable`; a `Gluing`
   with its legs `inl`, `inr` and the commuting square. The bridge theorem:
   `Gluing.glueEquiv` (functors out of the glued schema category into any
   category correspond to pairs of functors that agree on the kernel) and
   `Gluing.isPushout` (the square is a pushout in `Cat`). The strict
   non-interference check `Translation.checkFullyFaithful`, for acyclic
   schemas, with `checkFullyFaithful_sound` (the functor is full and faithful).
2. `States.lean`: entity-only states with `Σ_T` and `Π_T` (Kan extensions) and
   their adjunctions with `Δ_T`; attributed states in the strict formulation,
   their morphisms, and `Δ_T` on them. Data gluing for entity-only states
   (`entityStateEquiv`) and for attributed states (`stateEquiv`).
3. `Examples/Gluing.lean`: Orders and Shipping glued along a Customer/Address
   kernel; the gluing conditions, the glued schema and both legs checked with
   `decide`. A failing kernel: with a delivery address that Shipping equates
   with the address and Orders does not, the check fails and the leg from
   Orders is not faithful (`delivery_not_faithful`).

Not yet done: limits and colimits of attributed states, `Σ_T` for attributed
states, the check that declared composite translations agree, and strict
integration along a kernel with more than two inclusions. See Next steps.

Revision after the decision review of phases 1 to 3 (see Decisions), in order:

1. `CLAUDE.md`: the namespace rule. Done.
2. `Values.lean`: `bool` and `named n`; the strict non-interference check
   considers the value type a path reaches instead of all value types. Done.
3. `Schema.lean`: value-object annotations and their check; the gluing check
   reports the names that clash (`gluingClashes`). Done.
4. `States.lean`: attributed states with specified bijections to `K v`;
   `restrictState` and data gluing follow (`State.ext'`, `State.values_eq`).
   Done.
5. `PathEq.lean`, `Glue.lean`: classes of equal paths computed once per
   source; `decide +kernel` in the examples. Done.
6. `ContextMap.lean`: `J` presented by declared equations between routes
   (`routeEqns`), `D` on the quotient, which the translations respect
   (`coherent`, a proof obligation); lax integration and non-interference over
   `J`, with `endo_eq_id` carrying the rank argument to the quotient; kernel
   contexts, out of which every arrow is the empty translation; two arrows out
   of a kernel glue (`kernelGluing`), and the glued schema category is the
   pushout in `Cat` of their images under `D` (`isPushout_kernel`). Done.
7. Published languages: the check that a published language contains roots
   only (`Schema.RootsOnly`, decided by `checkRootsOnly`, and
   `ContextMap.Publishes` for the arrow from a published language to its
   owner). Done.
8. Examples: `Examples/Integration.lean` has seven contexts, the four of the
   Showcase module, the published languages CatalogPL and OrdersPL, and the
   Customers kernel, with a projection onto the Showcase map (`toDomains`,
   `reaches`). Variant is an aggregate root in Catalog; translations start at
   published languages, which contain roots only; Orders → Shipping is
   removed; the schemas lose what only Orders fed them and use `bool`,
   `named` and value objects. `Examples/Gluing.lean` takes the gluing of
   Orders and Shipping from the two arrows out of the kernel, with the pushout
   of their images under `D`. Done.

The revision is complete, with no `sorry`. Where it changes a module, it
supersedes the description under phases 1 to 3.

Next step 1, coherence by check, is complete, with no `sorry` (see Next steps).

Next step 2, phase 4, is complete, with no `sorry`: Julia reproduces the
phase 3 results on the example map, and `csd-check` accepts its certificate of
32 claims, in CI.

Next step 3, strict integration along several inclusions, is complete, with no
`sorry`: the example map with a second kernel, shared by Orders, Shipping and
Payments, is merged, and its merged map is checked (`Examples/Merge.lean`).

Next step 4, attributed states, is complete, with no `sorry`: attributed states
have all small limits and colimits, and `Δ_T` on them has a left adjoint exactly
when `T` is bijective on paths into value types; along the arrows of the example
map, `Σ_T` exists or is refuted (`Examples/Sigma.lean`).

Next step 5, phase 5, is complete, with no `sorry`: open schemas compose by
gluing along their interfaces, associatively and with identities up to
isomorphism of schema categories; machines of `Production` on them compose by
serial wiring; events follow the routes of `J` and project to the `Svc` events
of the Showcase map (`Examples/Open.lean`).

Revision after phase 5, in order:

1. `OpenMachine.lean`: the normal form of a checked state, its restriction along
   the identity (`CheckedState.normalize`, `normalizeIso`); the conformist
   machine keeps its state in normal form. Done.
2. `Rename.lean`: qualified names (`Schema.qualify`), isomorphisms of open
   schemas (`OpenSchema.Iso`), and the qualification of an open schema with its
   isomorphism to the original (`OpenSchema.qualify`, `qualifyIso`), given
   `checkQualify`. Two ordering contexts that share customers compose after the
   second is qualified (`Examples/Open.lean`). Done.
3. Aggregates as the unit of behaviour: option B, done as next step 6.

Next step 6, aggregates as the unit of behaviour, is complete, with no `sorry`:
a state of a context is a compatible family of aggregate states that satisfies
the equations across aggregates; a machine per aggregate checks a step against
its own schema, and the context reports the rules across aggregates that the
glued state breaks (`Examples/Open.lean`).

Next step 7, the native checker, is complete: `csd-check` is an executable
compiled to native code, a default target of `lake build`, and checks the
certificate of 32 claims in 0.3 s instead of 205 s; a second workflow builds it
on aarch64 Linux, and that executable checks the certificate on an Android
phone under Termux in 0.19 s.

`docs/approach.md`, section 14, relates the schemas to the double theories of
CatColab: a schema presents a model of the walking proarrow, a translation a
morphism of models, and the section lists what the correspondence leaves out.

Next step 8, problems and reports, is complete, with no `sorry`: the checks of
schemas and translations list their failures one by one, none exactly when the
check passes, and `csd-check --json` reports them for certificates and context
map documents (`Examples/Problems.lean`).

Next step 9, the model editor, is complete: `csd-editor` runs on the A52 since
2026-11-02, reached over Tailscale, and checks each document with the aarch64
`csd-check` through glibc-runner (the example map: 13 claims in 0.17 s).

Next step 10, value types, is complete, with no `sorry`: the built-ins
`datetime`, `timestamp`, `time` and `duration` and the type `optional v`
(`Values.lean`); one list of value types per document, its soundness with a
check and its problems, the admitted types, and normal forms of literals
(`Literals.lean`); the claims `valueTypes` and `declared`, the normalization of
the literals of certificates on reading, and their problems in reports. A map
document with each new type, an enumeration and optional attributes passes
`csd-check` (`Examples/Exchange.lean`); the Julia certificate carries the sample
of the workspace, whose literals are written in other forms, and its 43 claims
hold; literals that do not parse are problems (`Examples/Literals.lean`). The
editor edits the list of value types and the new types (csd-editor 09af7b5).

Next step 11, schema structure, is complete, with no `sorry`: value objects are
identified by all their fields, ownership references form a tree that reaches the
root (`Schema.ownerIter`), and schemas declare keys and subtypes
(`Schema.lean`); `Schema.State.Keys` is the condition on states, decided on
finite states by `FinState.checkKeys` (`toState_keys`), with value-object
identity and injective is-a references as consequences; gluing, qualification
and aggregate schemas carry keys and subtypes, and the claim `state` checks the
keys. `Examples/Structure.lean` has a value object with references, a nested
aggregate, intermediate entity types with the keys `{owner}` and
`{owner, item}`, a subtype, states that break each key, and the problems of a
broken variant, checked by `decide`. The Julia side reads, writes, glues and
qualifies keys and subtypes; its certificate of 46 claims holds. The editor
edits keys, members owned by members and subtypes (csd-editor 95aa7fb).

Next step 12, the first version of the Context Mapper import, is complete:
`cml_import.py` in csd-editor (bfc05c9), Python with the standard library, reads
a `.cml` file into a context map document and a report of what it did not
import, what it guessed, and notes, with their lines; the editor imports a file
into a new model through `POST /api/import` and shows the report. The 55 example
models of Context Mapper (`context-mapper-examples` at 3c28b41) import, and
`csd-check` holds 213 of the 218 claims of their documents; the 5 that fail are
aggregate-boundary problems in two models, where an entity type refers to a
member of another aggregate. The editor's CI imports the examples, and its tests
cover each rule of the import.

Next step 13, the category of value types, is complete, with no `sorry`: the
list of value types declares records and tables (`Literals.lean`); conversions,
their equations and the category with conversions of each schema, which
contains the schema category and the category of value types, and the
extension of translations to it (`ValueCat.lean`); interpretations as functors,
states with conversions and their equivalence with attributed states, through
which limits and colimits, `Δ_T`, `Σ_T` and its condition, and data gluing hold
(`VStates.lean`); path equality with conversions by normal forms, proved sound
(`ConvNF.lean`); the evaluation of finite states through conversions
(`VData.lean`); and the claims `pathEquality` and `conversion`.
`Examples/Conversions.lean` uses each kind of conversion and a record, proves two
path equalities as theorems and checks eight with `pathEqV`, and its certificate
passes. The Julia side evaluates the conversions of the workspace on literals in
normal form; its certificate of 70 claims holds. The editor edits records and
tables (csd-editor 65e95f0). Step 13 left two facts unproved, which step 14
proves: that equal morphisms have equal normal forms, and that the literals with
`TypeList.applyLit` form an interpretation.

Next step 14, translations that convert and keys through restriction and gluing,
is complete, with no `sorry`. It proves the two facts step 13 left open:
completeness of the normal forms of
conversions (`ConvComplete.lean`): for a sound list of value types, `convEq`
decides path equality of conversions (`convEq_iff`), and `pathEqV` decides path
equality in `S.vcat L` out of a value type and in free and acyclic schemas
(`pathEqV_iff_of_free`, `pathEqV_iff_of_acyclic`); and the literal
interpretation (`LitInterp.lean`): the literals that fit a type, with
`convLit`, form an interpretation `litInterp`, the literals in normal form fit
their type, `applyLit` computes the interpretation on paths, and equal paths of
conversions give the same literal. `Examples/Conversions.lean` refutes an
equality of tables with `pathEqV` (`status_active_ne`) and proves an equation
on all literals of a named type over `timestamp` (`instant_date`). The
conversions of `datetime`, `date` and `time` out of timestamps are computed on
the characters of the text (`List.take`, `List.drop`, `List.dropLast`).
Translations that convert: `Translation.VValid L T S S'` lets an attribute go to a
path that ends in conversions, with equations checked in `S'.vcat L`
(`checkVValid`, by `Schema.pathEqV`); a valid translation is valid with
conversions (`Valid.vvalid`), and for a sound list an inclusion valid with
conversions is valid (`VValid.valid_empty`, from the faithfulness of
`Schema.vinc`, `Schema.pathEq_of_vPathEq`). Such a translation induces a functor
between the categories with conversions (`Translation.vfunctor`), `Δ_T` on states
with conversions (`vrestrictState`), and `Δ_T` on finite states
(`FinState.vrestrict`, isomorphic to it, `vrestrictIso`) and on literals
(`FinState.vrestrictLit`, `isVRestriction_vrestrictLit`). Composites
(`Translation.vcomp`) and the check of equal functors carry over (`VCompose.lean`).
A context map has a sound list of value types, its arrows are valid with
conversions, and `D` goes to the categories with conversions; a published language
is a translation that keeps entity types apart and goes to roots
(`Translation.RootsOnly`); strict integration and merges stay with the inclusions
out of kernels. In the example map, OrdersPL publishes the date an order was
placed and Orders records its instant: `placedOn ↦ placedAt.date`
(`Integration.ordersPublish`). The claims `translation` and `restriction` accept
translations that convert, `Translation.vproblems` explains their failures, and
the Julia side restricts the state of Orders to OrdersPL through the conversion;
`Exchange.publishCertificate` checks the restriction in Lean.
The normal form (`NormalForm.lean`): `Translation.ext T S S'` is `S'` with the
image of each entity type of `S` renamed after it and a derived generator with the
equation `g = T g` for each generator of `S` whose image is another path;
`checkNormalForm` checks that `T` keeps entity types apart, that the extension is
well formed and includes `S`, and, by `checkSameFunctor`, that the translations
between the extension and `S'` are inverse and that the inclusion followed by the
one to `S'` is `T`. When it passes, the extension presents a category isomorphic
to that of `S'` and the functor of `T` factors through it (`normalForm`).
`Examples/NormalForm.lean`: OrdersPL → Payments factors through Payments with
payers named `Customer`, invoices named `Order` and four derived generators; the
published language contains roots only of the extension, which is an open schema
with it as input. CatalogPL → Orders, which sends two entity types to one, fails
the check.
Keys through restriction (`Keys.lean`): `Translation.KeysKept T S S'`, decided,
holds when each key of `S` has a field that goes to the empty path, or `S'` has a
key on `T e` whose fields are images of fields of the key. `Δ_T` then sends states
that satisfy the keys of `S'` to states that satisfy the keys of `S`
(`restrictState_keys`), and the checks on data agree (`restrict_checkKeys`, and
`vrestrict_checkKeys` along a translation that converts). The claim `keysKept`
states it; a map document checks it for each arrow, and an arrow that fails it has
the problem `keyNotKept`. Every arrow of the example map keeps keys
(`Integration.keysKept`); the broken map has an arrow that sends the street of an
address to its city, which loses the key of the value object `Address`.
Keys through gluing: `Schema.State.KeysOf Y B` states that `Y` satisfies the keys
of `B`; along an inclusion the restriction satisfies the keys of the included
schema exactly when the state does (`Translation.keys_restrict_empty_iff`). A
state of a glued schema satisfies the keys of the two schemas exactly when its
restrictions satisfy their keys (`Gluing.keysOf_iff`), and it then satisfies the
keys of the glued schema (`Gluing.keys_of_keysOf`); `Gluing.keyedStateEquiv` and
`Schema.keyedFamilyEquiv` restrict data gluing and the family equivalence of the
aggregates to such states. `Examples/Gluing.lean` states keyed data gluing for
Orders and Shipping.

Revision after the review of step 14 (see Decisions), complete, with no `sorry`:

1. Keys along translations that convert (`Keys.lean`): `Schema.VState.Keys` is
   the condition on states with conversions; `Δ_T` along a translation that
   converts keeps keys under `KeysKept` (`Translation.vrestrictState_keys`), and so
   does the restriction computed on literals, which `csd-check` runs
   (`FinState.vrestrictLit_checkKeys`); `Gluing.keyedVStateEquiv` is data gluing of
   states with conversions that satisfy the keys.
2. Agreement and conformance on a shared schema (`VStates.lean`, `LitData.lean`):
   `Translation.Agree` and `Translation.Conforms` relate a state of an owner and a
   state of a consumer on a published language; the restrictions of a glued state
   agree on the kernel (`Gluing.agree`); when two states agree and the first
   translation keeps keys, the restriction of the second satisfies the keys of the
   shared schema, whatever its translation (`Translation.Agree.keys`). On data:
   `FinState.Agrees`, from equal restrictions, and `FinState.ConformsTo`, from a
   homomorphism between the restrictions; the claims `agreement` and
   `conformance`. In `Examples/Exchange.lean`, Payments with an invoice for the
   order agrees with Orders on OrdersPL, Payments before the invoice conforms
   without agreeing, and an invoice dated in another time zone does neither.
3. The claim `restriction` has one meaning, in the literal interpretation
   (`FinState.IsVRestriction`), along translations that convert or not.
4. Context map documents (`MapCheck.lean`): the conditions on the map (distinct
   names, arrows out of kernels that keep names, arrows marked as publishing that
   keep entity types apart and reach roots, no cycle, declared route equations
   that hold), `MapDoc.check`, and `MapDoc.contextMap`: a document that passes is
   a context map on its contexts, with lax non-interference
   (`MapDoc.nonInterference`) and its published languages (`MapDoc.publishes`).
   `csd-check` checks the conditions after the claims; the report has an entry
   `map` and the problems `kernelTranslation`, `entitiesMerged`,
   `publishedMember`, `duplicateContext`, `duplicateArrow`, `cycle` and
   `routeEquation`. The example document is a context map, checked in the kernel
   (`Exchange.map_check`, `documentMap`); the diamond of `Examples/Routes.lean` is
   one with its declared equation (`Routes.documentMap`); the broken map has each
   new problem.
5. The normal form in use: the claim `normalForm`, and in
   `Examples/NormalForm.lean` Catalog and a storefront composed as open schemas
   along the published language of Catalog, through the normal form of the
   storefront's translation (`catalogWithStorefront`). The same module has a key
   kept through a renamed field and one kept through the empty path.
6. The exchange format is `csd-ddd/2`; the readers accept `csd-ddd/1`.
7. The Julia side claims the normal form of OrdersPL → Payments, the agreement of
   Orders with a state of Payments that invoices both orders, and the conformance
   of the state that invoices one, by a homomorphism Catlab finds; its certificate
   of 82 claims holds. The committed certificate is the one the run writes, and CI
   fails when the two differ.
8. The 55 example models of Context Mapper, imported by csd-editor at 65e95f0,
   hold 213 of their 218 claims with the new checks as before: no arrow loses a
   key, and no map has a cycle or a name declared twice.

csd-editor at 65e95f0 passes its tests with this `csd-check`. It writes
`csd-ddd/1`, does not mark publishing arrows and does not show the entry `map` of
a report; the `csd-check` on the A52 is the one of step 13.

Next step 15, the closure, is complete, with no `sorry`.
The closure of a state (`Closure.lean`): `State.KeyRel` is the least family of
equivalence relations on the elements of a state that the morphisms of the schema
respect and that relates two entities whose fields of a key are related; a
morphism into a state that satisfies the keys identifies related elements
(`KeyRel.app_eq`). A state is consistent when the relation identifies no two
distinct values, which holds exactly when it has a morphism into a state that
satisfies the keys (`consistent_iff`). The closure of a consistent state is its
quotient (`State.closure`); it satisfies the keys, and a morphism into a state
that satisfies the keys factors through it in one way (`closureHomEquiv`), so the
states that satisfy the keys are reflective in the consistent states
(`closureAdjunction`, `keyedReflective`).
Merges: the closure of a pushout of states that satisfy the keys is their pushout
among such states (`isPushout_closure`, `merge_existsUnique`), and a pushout that
is not consistent has no compatible pair of morphisms into such a state
(`not_consistent_of_isPushout`).
`Σ_T`: under `AttrBijective`, the closure of `Σ_T X` is left adjoint to `Δ_T` from
the states that satisfy the keys, on the states whose `Σ_T X` is consistent
(`Translation.keyedSigmaAdjunction`); `Σ_T X` is consistent exactly when `X` has a
morphism into the restriction of a state that satisfies the keys
(`sigmaConsistent_iff`). The adjunction does not use `KeysKept`; with it, `Δ_T`
of a state that satisfies the keys satisfies the keys of the source.
Limits: the limit of a non-empty diagram of states that satisfy the keys
satisfies them (`keys_of_isLimit`); the terminal state does not in general
(`Examples.Closure.terminal_not_keys`).
States with conversions: `VState.closure` and `VState.closureHomEquiv`, through
the equivalence with attributed states.
On data (`ClosureData.lean`): `FinState.closure` merges the classes of entities
that agree on a key or that two entities of one class refer to, builds the state
of the classes, and checks it; `closure_closed` states that a result `closed` is
the closure of the state, `closure_inconsistent` that a result `inconsistent`
shows that the state is not consistent. `FinState.sum` puts two finite states side
by side, and its state is their coproduct (`sumIsColimit`, from
`State.isColimitOfEntities`: colimits of states are detected at the entity types).
`merge_closed` and `merge_inconsistent` are the two cases of a merge by keys.
`Examples/Closure.lean`: two lists of products and variants merge by SKU, and then
by product and size, into three products and four variants, the coproduct of the
two lists among the states that satisfy the keys (`merge`); a list that names a
product differently does not merge (`no_merge`); the checks run in the kernel.
`Examples/Sigma.lean` has the adjunction with keys along OrdersPL → Payments.

The editor follows the format of the revision after step 14 (csd-editor 4b87d3f,
on `main` since 2026-11-16, not yet on the A52): it writes
`csd-ddd/2` and reads `csd-ddd/1`, marks an arrow as a published language from
its menu, completes the image of an attribute with the conversions out of its
value type, and lists the problems of the map with the context map. The import
of Context Mapper models marks the arrow from a published language into its
upstream, and gives the entity types it adds to a downstream context the
published keys: without them the arrow into the downstream context failed
`keyNotKept`, which the editor's browser test shows on a model of two contexts.
The 55 example models hold 213 of their 218 results as before. The `csd-check`
on the A52 is the one of step 13, which refuses `csd-ddd/2`; the editor and the
checker are deployed together.

Next step 16, event types, is complete, with no `sorry`.
`EventType.lean`: an event type has a name, references and attributes; over a
published language `P` its schema `ev.over P` is `P` with the entity type of the
event, an aggregate of its own and a value object when the event type has a field,
and `EventType.check` decides
that the name is new, the references go to entity types of `P`, the schema is well
formed, so that the references reach roots, and `P` is included in it. An
occurrence gives an entity for each reference and a value for each attribute;
`occ.state ev X` is the state `X` of `P` with one entity of the event type, and
`Occurrence.check` that it is a state of the event schema. A checked occurrence
names entities of `X` (`resolves`); one with a dangling reference or without a
field is refused (`check_eq_false_of_dangling`, `check_eq_false_of_missing`).
`Occurrence.checkAt` checks an occurrence in a context, against the view of its
state along its translation, which may convert; the references then name entities
of the context, of the images of their targets (`resolvesAt`), and two contexts
whose states agree on the published language accept the same occurrences
(`checkAt_of_agree`). `CSvc.emitOccurrence` (`Events.lean`) emits a checked
occurrence as an event of its context and nothing otherwise.
The format has event types on the contexts of a map document, and the claims
`eventType` and `occurrence`; a report names a dangling reference
(`danglingReference`), a field without a value (`occurrenceField`), and the
problems of an event type (`eventName`, `eventTarget`, and those of its schema).
In the example map, OrdersPL publishes `OrderPlaced` (the order, its customer, the
instant). `Examples/Events.lean`: an occurrence passes in Orders and, since the
states agree on the published language, in Payments, where its order is an
invoice; an occurrence that names a second order is refused, and so is the
occurrence in Payments before the invoice; an endpoint of OrdersPL emits it, and
Payments receives it along the arrow and issues its invoice. The Julia side claims
the event type and the occurrence in Orders and in Payments; its certificate of
85 claims holds.

Next step 17, the full version of the Context Mapper import, is complete.
`cml_import.py` in csd-editor (67d3924, on `main` since 2026-11-17 and on the
A52) makes value objects without references record types
of the list of value types: those that are not roots, not abstract and in no
hierarchy, whose fields are single attributes of types that are not records. A
field of that type is an attribute, and a collection of it an intermediate entity
type with the key `{owner, value}`; a value object of the same name with other
fields in another context stays a value object. Domain events become event types
of each published language that publishes the root of their aggregate, and
otherwise of their context, with the fields of the domain events they extend;
references to anything but a root, nullable references and collections are
reported and left out, and abstract domain events are not event types. The editor
lists the event types of a context, edits their names, references and attributes
in place, and shows the problems of `csd-check` at their rows. An event type
without fields is now checked: its entity type is not a value object
(`EventType.over`, `Examples/Events.lean`: `ordersClosed_check`,
`closed_orders`), and the report gives a target that is not an entity type once.
The 55 example models of Context Mapper, imported again, have 37 record types and
41 event types, 7 of them published (30 of the 45 domain events have no field);
they hold 213 of their 218 results, as before, and the 5 that fail are the
aggregate-boundary problems of two models. The `csd-check` on the A52 reads
`csd-ddd/2` (csd 14c93d1 or later): the deploy checks the example map of that
format with it.

csd-editor b6afc25 (on `main` since 2026-11-30, on the A52 by 2026-12-07) keeps
the `.cml` source of an imported model and edits it: each pause in typing imports
it again and checks the result with `csd-check`, problems are marked at the lines
they come from, fixes are edits of the text, and changes made in the cards of a
declared bounded context are written into it (`CML-EDITOR.md` in csd-editor).

Descriptions: the exchange format carries an optional `doc` on contexts, arrows,
event types, entries of the list of value types, references, attributes and the
fields of records, and a schema's `entityDocs` for its entity types (`Json.lean`).
The readers ignore them: `Examples/Exchange.lean` reads a map with descriptions as
the same map without them, and `julia/test` does the same for schemas,
translations and the list of value types. csd-editor cbdbd76 (on `main` since
2026-12-08) writes them in its cards and its text view, and checks
that the real `csd-check` gives a map with a description on every object the
report of the same map without them; it is phase 1 of the design of models as
the reference of the architecture of software (`MCP.md` in csd-editor).
A step of a lifecycle carries two more notes that the readers ignore: `name`, the
verb of the step, and `by`, who takes it. The exported example map
(`Exchange.exampleMap`, `cli/test/example-map.json`) describes each context,
entity type, arrow, event type and value type and the fields whose names do not
say it all, names each step of its lifecycles and who takes it, and reads as
`map` (`MapDoc.fromJson exampleMap`). It declares the four value types its
schemas use (`mapTypes`); the workspace keeps the whole list of value types,
which the conversions and the samples use.

Arrows that include their source (format `csd-ddd/3`, `Includes.lean`): an arrow
marked `includes` gives its target the declarations of its source, which the
target does not list; `MapDoc.fullSchema` computes the schema of each context,
and the certificate of a document holds the full schemas, so every claim and
condition is about them. A document without such arrows has the schemas it lists
(`fullSchema_of_included_nil`). `Examples/Includes.lean`: a published language of
orders and lines included by its owner and by a consumer, whose full schemas hold
its declarations without its aggregate; the map passes its claims and conditions
in the kernel (`map_check`) and is a context map (`documentMap`); a kernel
included by two contexts that a third includes is counted once; an arrow that
includes and renames fails `includeTranslation`, which the broken map also has;
a consumer that lists a declaration it includes fails its well-formedness. The
readers accept versions 1 to 3, the Lean writers write version 3, and the Julia
side, which writes no context map, still writes version 2. csd-editor a968d44
(branch `claude/includes`) reads and writes version 3, computes full schemas as
`fullSchema` does, and edits the mark on an arrow; the model of its own
architecture lists the 37 messages of its API once, in the published language,
instead of in it and in four contexts that held copies (3657 lines to 1115), and
passes this `csd-check`.

Next step 18, a toy model of behaviour, is complete, with no `sorry`.
`Behaviour.lean`: an abstract state space is a finite set of states preordered
by reachability (`StateSpace`), a thin category; a step relation presents it,
and `GeneratedBy` checks that the order is the reflexive transitive closure of
the steps (`le_iff_of_generatedBy`). Maps between spaces are monotone
(`StateMap`). Propositions (`Formula`) have `always p`, the intuitionistic
connectives, and along a map reindexing and the two quantifiers; `holds` is
their Kripke semantics, so a formula that holds at a state holds at every state
reachable from it (`holds_mono`), double negation reads as recoverability
(`holds_not_not`), and `ex f ⊣ pull f ⊣ all f` (`ex_le_iff`, `le_all_iff`). An
owner with its publication `f` and a consumer with its view `g` of a published
language glue asynchronously, the view at or behind the publication (`comma`,
the comma of thin categories), or synchronously, the view equal to it
(`pullback`), whose states are the consistent asynchronous ones
(`comma.consistent_iff`). When the consumer follows the published language
(`Follows`), the asynchronous system restores consistency by moves of the
consumer alone (`comma_restorable`) and the synchronous one leaves the owner
free (`pullback_fst_follows`), as the asynchronous one always does
(`comma_fst_follows`); a condition on a part then says the same about the system
(`pull_always`). Beck–Chevalley holds for the comma, and for the pullback when
the consumer follows or the owner explains the publication (`Explains`).
`Examples/Behaviour.lean`: an order of five states, its published language of
four, a shipper that waits for the payment and one that ships on placement. The
first follows; the asynchronous system of 13 states settles (`¬¬□` of
consistency) and never holds a shipment for a cancelled order. The eager shipper
does not follow: asynchronously (17 states) it keeps a shipment for an order the
owner cancels, and one reachable state never becomes consistent again;
synchronously (9 states) it is safe because it narrows the owner, which can no
longer cancel a placed order once the shipment exists. Every result of the
example is checked with `decide`.
Types followed: a type of entities over a state space (`Entities`) gives the
entities that exist at each state, which keep existing along reachability, and
the quantifiers `any` and `every` range over it, so the formulas are a fragment
of the internal language whose types are subobjects of constant copresheaves.
Aggregates are independent: a family of them has the families of their states
(`StateSpace.pi`), each member moves alone, and the members form a type, all of
them or those that exist. A formula holds of every member exactly when it holds
of each, and so does its recoverability (`holds_not_not_every_members`,
`holds_not_not_every_alive`); a rule across the members narrows the family to a
subspace (`StateSpace.sub`). In the example, the asynchronous system of `n`
orders settles for every `n` and with the eager shipper for no `n > 0`, and every
order placed, now or later, can always end shipped or cancelled, all from the
results for one order; two orders that claim the one item in stock can both ship
without the rule that at most one holds it, and cannot with it.

Next step 19, behaviour over a schema, is complete, with no `sorry`.
`Lifecycle.lean`: a lifecycle of a root of a schema has finite stages, with a
stage `absent` below all others, and reads the stage of each entity of the root
from a finite state; `Reads` checks that an entity is absent exactly when the
state has no such entity. `byPresence` reads presence alone and reads every
state. Along a translation that sends an entity type of the published language
to the root, presence read from the view of a state is the presence of the
stage read from the state (`present_view`), so the publication of a lifecycle
is restriction. Two states that agree on the published language give a
synchronous state of the owner's and the consumer's lifecycles
(`present_eq_of_agree`), and a consumer whose view has no more entities than the
publication an asynchronous one (`present_le_of_size_le`); `asyncState` and
`syncState` build the states of the families of gluings. A checked occurrence of
an event type names a present entity (`occurrence_present`), and `occurrences`
is the type of the occurrences emitted so far, one for each published entity.
`Examples/OrderLifecycle.lean`: the lifecycle of an order of Orders read from its
`status`, the invoices of Payments by presence, and OrdersPL between them. The
policy over `OrderPlaced`, that for every occurrence an invoice of its order
remains reachable, holds in every state of both gluings for any number of
orders, from the check of one order of 9 and of 5 states; the policy that every
placed order is paid fails. The data states of `Examples/Events.lean` give an
asynchronous state before the invoice, in which the occurrence `placed` names a
present order and the invoice is missing, and a synchronous state with the
invoice, from `views_eq`, reachable from the first.

Next step 20, behaviour along time, is complete, with no `sorry`.
`Runs.lean`: a run of a step relation is a sequence of states, each followed by
a step or by itself; a run is fair for a set of steps when each of them, from a
state that recurs, is taken again and again (strong fairness per step), and
`Inevitably` holds when every fair run reaches a condition. With every step
fair, inevitability of a formula is its double negation, recoverability
(`inevitably_of_not_not`, and `not_not_iff_inevitably` when fair runs exist from
every state). With some steps fair, `stuck` checks inevitability on a finite
space: it removes, round by round, the reachable states where the condition
fails and from which a fair step leaves, and the states that a fair run avoiding
the condition visits again and again are never removed (`inevitably_of_stuck`);
a state where the condition fails and no fair step leaves is a counter-example
(`not_inevitably_of_stays`). The comma is what remains of an owner's run and a
consumer's run glued with a delay (`Delay.state`), a delay of zero giving the
pullback. A fair run of a family projects to a fair run of each member, so
liveness is checked per aggregate (`inevitably_proj`, `inevitably_pi`).
`KripkeJoyal.lean`: the formulas of `Behaviour.lean` are interpreted in the
presheaves on the stages of a state space, by the operations of the topos on the
subobjects of the terminal presheaf: Mathlib's lattice of subpresheaves, the
Heyting implication as the right adjoint of the meet, the inverse image along a
map with its two adjoints, and the quantifiers over a type of entities as the
image along the arrow to the terminal presheaf and the right adjoint of the
preimage. The interpretation holds at a state exactly when `Formula.holds` does
(`holds_interp`), and the Kripke–Joyal theorem follows by Yoneda
(`kripkeJoyal`): the correspondence stated in item 18 is proved.
`Beth.lean`: the nodes of the tree of runs, ordered by extension, with the bar
topology of a set of runs, a Grothendieck topology for every set; fewer runs give
more covers, so each fairness assumption enlarges the topology. Beth forcing is
the interpretation in the sheaves for the bar topology, built with Mathlib's
`Subpresheaf.sheafify` (`beth_iff_sheafInterp`), every interpretation is a
subsheaf of the terminal sheaf (`isSheaf_sheafInterp`), and an atom is forced at
the root of a state, for the fair runs, exactly when it is inevitable from that
state (`beth_always_root`).
`Examples/Liveness.lean`: the order and its invoice of
`Examples/OrderLifecycle.lean` with their steps; the issue of the invoice and the
cancellation of an unpaid order are the fair steps, the payment is not. Every
placed order is inevitably paid, shipped or cancelled, and not with the issue of
the invoice alone fair; with it fair, consistency is inevitable from every
state; with every step fair, the policy of item 19 gives that the invoice is
inevitably issued. For any number of orders, every fair run from a state where
all are placed reaches one where all are settled and invoiced, from the check of
one order of 9 states, and in the data state before the invoice the order is
inevitably settled and invoiced. In Beth semantics, from a placed order without
invoice, "paid or cancelled" is forced and neither side is: one fair run ends
paid, another cancelled.

Next step 21 is complete, with no `sorry` in this repository. The format
`csd-ddd/4` declares, on a context, lifecycles of its roots: the attribute whose
finite value type gives the stages, or none for a lifecycle by presence, and the
steps, from a stage or from absent, with whether each is fair and the event types
it emits; on an arrow, whether the consumer glues asynchronously, and policies at
an entity type of the published language. `Steps.lean`: the order that a step
relation on a finite type generates, computed by rounds of finite sets and equal
to the reflexive transitive closure (`StateSpace.ofSteps`, `ofSteps_le_iff`), so
the steps of a lifecycle generate its order by construction. `Policies.lean`: a
lifecycle whose steps reach every stage from absent is a lifecycle of
`Lifecycle.lean` (`Stages.lifecycle`); a stage of the owner or of a consumer
maps to a stage of the published language through the image of the attribute, a
path of conversions, and the map must be monotone; the owner and each consumer
with a lifecycle glue as a comma or a pullback (`pullback.step`). The consumer
follows (`Follows`) when each published stage reachable from the view of one of
its stages is the view of a stage reachable from it; the check is sound
(`follows_of_followWitness`), and a failure names such a stage. A policy holds a
formula from the states where its condition holds, or makes a condition
inevitable; it is checked on the states of one aggregate, the check is sound
(`Policy.holds_of_check`, `Policy.inevitably_of_check`) and extends to every
family of aggregates (`Policy.holds_family`, `Policy.inevitably_family`).
`MapDoc.behaviour` lists the claims, which `csd-check` reports with the others.
The example map declares the lifecycle of an order, read from its status, with
the timeout as a fair step, the invoices of Payments by presence, and the
policies of `OrderLifecycle.lean` and `Liveness.lean` on the asynchronous arrow
from the published language of Orders into Payments: its nine claims about
behaviour hold, in the kernel (`map_behaviour`). `brokenMap` adds a consumer
whose bills cannot be cancelled, which does not follow, and a liveness policy
without a fair step, which fails; `lifecycleMap` fails one claim of each other
kind. `csd-export` writes the example map to `cli/test/example-map.json`, and
`cli/test/check_report.py` checks the claims that `csd-check` reports on it.
`stuck` computes each round once (e5a2c2f): on the example map of csd-editor
without its fair steps, where two liveness policies fail, `csd-check` answers in
0.14 s instead of 5.4 s. csd-editor 74f7af3 edits lifecycles and policies: a
context lists the lifecycles of its roots, with their stages, their steps as text
and their policies; an arrow out of a published language into a consumer shows
its gluing and its policies; both list the claims of the last check, and the
problems are shown at their rows. Its tests, CI and deploy use `csd-check` from
e5a2c2f. A failing policy is reported with the state from which it fails and, for
a liveness policy, the states among which fair runs may stay; a consumer that
does not follow, with its stage and the published stage it does not follow
(9a9f8fb). csd-editor f2e8232 (on `main` since 2026-12-15) draws the lifecycle of
a root as the graph of its stages and steps, and the glued states of an arrow as
a grid of the stages of the owner and of the consumer, on which it marks the
states from which a policy fails; it computes these states and evaluates the
policies as `csd-check` does, and its CI checks that the two agree on every
policy of the example map and of a toy model glued both ways. csd-editor
ddb1150 (on `main` since 2026-12-15) adds a lifecycle from the card of a root,
with its stages read from an attribute, a new attribute of a new enumeration or
presence, and steps proposed through the stages, refused while a stage is not
reached; and on a consumer arrow, the published stage each stage of the consumer
reads as, with a view table proposed when its stages do not go to published
ones: on the toy model, the proposal is the table written for each shipper.

Next step 22 is complete, with no `sorry`.
`MapSpace.lean`: a diagram of parts and of arrows, each with the owner's and the
consumer's maps to a published state space and whether it glues asynchronously
(`MapDiagram`); its space, the families of states that agree along every arrow,
is the limit, lax along the asynchronous arrows (`lift`, `proj_lift`,
`lift_unique`); it restricts to the comma or the pullback of each arrow
(`toComma`, `toPullback`); a step moves one group of parts glued synchronously
(`MapDiagram.step`). A diagram of one arrow has the space and the steps of that
gluing (`MapDiagram.pair`, `toComma_ofComma`, `ofComma_toComma`, `step_comma`,
`step_pullback`). A formula read along a restriction that follows says the same
as the formula (`Formula.holds_along`). For a published language with its owner
and consumers (`MapDiagram.star`), the restriction to a consumer follows when
every other consumer glued synchronously follows (`toComma_follows`,
`toPullback_follows`), and the projection to the owner when every synchronous one
does (`owner_follows`). `Examples/WholeMap.lean`: no shipper of an order ships one
that the other, both asynchronous, has seen cancelled (`shippers_safe`), a policy
that no gluing of one shipper states; the restriction to one shipper follows, so
the policy of that gluing says the same on the whole map (`shippers_async_safe`);
two synchronous consumers that follow different branches of the published stages
stop the owner where neither pair does (`syncBranches_not_done`,
`syncBranches_owner_not_follows`), and glued asynchronously they do not
(`asyncBranches_owner_follows`, `asyncBranches_done`). The format `csd-ddd/5`
carries policies of a published language on an entity type, under `policies` of
its context. `Policies.lean` builds the states of one aggregate of the whole map:
the lifecycles linked to the owner's lifecycle, directly or through other
published languages, at most one per context and 4096 families of stages
(`MapDoc.wholeSpace`), with the arrows between them as a diagram of
`MapSpace.lean` (`Link.space`); its policies are checked there, with the
soundness of item 21. The checks compute on a list of all the states of a space
(`Space.complete`): the order of a lifecycle is read in a table computed once
(`Stages.space_le`), the values of a formula at all states at once
(`PolicyFormula.eval_eq`), and inevitability by one fixpoint for all states, the
fair successors of each listed once (`stuckOf`, `inevitably_of_stuckOf`).
`Examples/Shippers.lean`: the toy model of csd-editor with a second shipper and a
chain through ShippingPL to Notifications; of its policies of OrdersPL on `Order`,
three hold over the whole map, among them one along the chain and one liveness
policy, and one fails, reported with the state of the four lifecycles from which
it fails. `csd-export` writes it to `cli/test/whole-map.json`, `check_report.py`
checks the report, and `csd-check` answers in 0.4 s. On this map without the
stage `pendingCancelled`, the checks without the tables, the evaluation at all
states and the single fixpoint took 49 s, and take 0.4 s with them, with the same
report. A problem of a policy of a published language names its context, its
entity type and the policy (ae538fd). csd-editor 0118eca (on `main` since
2026-12-15) writes and reads `csd-ddd/5`: the page of a published language lists, at each of its entity types,
the contexts the whole map links and the number of its states, and its policies
over the whole map with their claims; the diagram draws the states in lanes, one
per context, with the state from which a policy fails picked, its steps, and the
states where a failing claim fails to step through. It builds these states as
`csd-check` does, and its CI checks that the two agree on every policy of
`whole-map.json`, glued as it is, all synchronously, and with one arrow
synchronous. Its tests, CI and deploy use `csd-check` from ae538fd.

csd-editor 38fae52 gives the trace of a state: a shortest run from the initial
state to it and, when a policy fails from it, a run on that shows the failure;
for a claim of inevitability, a lasso into the states among which fair runs may
stay. csd-editor 1eac8a1 imports lifecycles from Context Mapper: an enum marked
`aggregateLifecycle` gives the stages of the root of its aggregate, the
attribute of the root that holds it gives the stage attribute, and the state
transitions of operations (`write [A -> B]`) and of the delegating steps of
flows give the steps, with the events they publish or emit when these are event
types of a published language with a reference to the root. The `.cml` source
holds the steps of these lifecycles; fairness and policies stay in the editor
and are kept across imports. Of the 55 examples of Context Mapper, six declare
lifecycles; each imports with its steps, five or eight. csd-editor 8613a9b adds
the operations `value_type` and `remove_value_type` to proposals, so that an
agent proposes an enumeration, an attribute of it and a lifecycle with its
values as stages together. The three commits run on the A52 since 2026-12-16.

csd-editor fc1d6f9 carries lifecycles into contracts and into the check of
code. The contract of a published language states the lifecycle it declares of
an entity type, by an attribute, as the annotation `x-csd-lifecycle` of its
definition; the JSON of messages does not change, and the convention stays
csd-json/1. `csd_contracts.py transitions` checks observed changes against it:
the stage after is reachable from the stage before, or one step away with
`--exact`. The tests of csd-editor check each change of an entity that the
answers of its API show. The check of code reads the writes of stage attributes
by literals, in Python and JavaScript: a creation is a step from absent, an
update in Python a step from each stage that the tests around it leave possible,
any other update a step from some stage. A write that is not a step of a
lifecycle of the context of its file is a disagreement, whose fix of the model
is the step added, as an operation of a proposal. A proposal to csd-editor's own
model declares the lifecycle of Proposal in EditorApi and in Server, the steps
that `server.py` writes; all 64 claims hold with it.

csd-editor 0c505bf runs the check of code on a second target, ygo-ct, a
TypeScript application with its model in the editor. The extractor reads
TypeScript: imports of `./x.js` and `./x` are of `x.ts`, declarations of types
are symbols, and properties of types are not writes. A context holds what it
includes through a chain of arrows that include, as in its full schema
(`MapDoc.includedOf`), so a use of what it includes through another needs no
arrow of its own. On ygo-ct the check gives 15 disagreements: 2 uses that the
model lacks, 7 uses around a published language that is a part of its owner's
module (bindings take whole files), 3 uses between the views of contexts, and 3
writes of a state computed at run time read as creations. With each step of the
lifecycles of Target and Suggestion removed in turn, the check of writes finds
the 3 steps from absent and none of the 15 others: Target's updates set a status
taken from the request, and Suggestion's status is computed, not written.

csd-editor c3cae7e binds symbols to any element: an import of a symbol bound to
an element is a use of that element, so a published language that is a part of
its owner's module is bound to the types and services of that part. A write of a
stage carries the type of its object where the code states it (a constructor,
`this` and `self` in a class, the annotation of a variable, a parameter or a
return type, `as` and `satisfies`), and a write of a type bound to an entity type
is checked against the lifecycles of that root from the code of any context. On
ygo-ct the check gives 12 disagreements: the uses around a published language
that remain name what a context takes outside the language (the ban of a card,
the card information of YGOPRODeck, two views), and Target's update to built is
an update over a stage not known, no longer a creation. With each step removed
in turn, the check of writes finds 2 of the 18; removing every step into built
from a stage is found as `step:Targets.status:?->built`.

csd-editor 720324d gives the page two ways in, describing a business and
understanding a codebase, and states the model in the words of a business: an
arrow is a relationship, a policy a guarantee, and an arrow glued
asynchronously one that follows asynchronously; the format, `csd-check`, the
text forms and the MCP operations keep their names. The page of the map lists
the contexts in overview, each with its concepts, the published languages it
owns and their readers, and what it depends on and through what, and answers
whether one entity type may refer to another (`ask.js` `mayUse`); search starts
with what a whole name is (`ask.js` `define`). A glossary lists the terms of each
context with their descriptions, edited in place, and their names in the other
contexts along relationships, and the words that two contexts declare without a
chain of relationships between the declarations; it downloads as Markdown.

csd-editor 937ac23 reads and writes the names and takers of steps
(`pay: placed → paid by Customer`), names a step imported from Context Mapper
after its operation or flow command, and finds a step by `define` as
`Order.pay`. Each kind of problem of `csd-check` and of disagreement of the
check of code carries a line on why it matters, in plain words. The page of a
relationship names the patterns of domain-driven design it follows, read off
the model: published language, shared kernel, open host service, conformist or
anti-corruption layer. Its example is `exampleMap`, with descriptions and named
steps.

## Next steps

In order. Each item states what it defines and proves, and when it is done.

![The next steps in order, with the dependencies between them.](docs/figures/next-steps.svg)

### 1. Coherence by check

Done. The obligation `coherent` of a context map can be discharged by a check
(`Compose.lean`, `ContextMap.lean`):

- `Translation.comp T S S' U`: the composite of deep translations, entity images
  composed and each generator sent to the image under `U` of its image path
  under `T`; `comp_valid`, and `functor_comp`: the functor of the composite is
  the composite of the functors. The empty translation from a schema to itself
  has the identity functor (`functor_empty_self`).
- `Translation.checkSameFunctor`: two translations between the same schemas
  have the same entity images and, for each generator, image paths equal in the
  target; `checkSameFunctor_sound`, and `checkSameFunctor_iff` when path
  equality in the target is decided.
- `routeTranslation p`, the composite along a route, with
  `routeDiagram_map`: the functor of a route is the functor of its composite.
  `RouteEqn` lists declared equations, `checkRouteEqn` checks one, and
  `coherent_of_check` gives `coherent` from the checks; `routeDiagram_map_ne`
  refutes an equation whose check fails.
- `Examples/Routes.lean`: a diamond whose declaration the check accepts by
  `decide`, and a variant whose composites differ, with different functors.

### 2. Phase 4: Julia and certificates

Done. Julia reproduces the phase 3 results on the example map, and Lean accepts
its certificate (`DDD/docs/approach.md`, section 10).

1. `Json.lean`: the exchange format `csd-ddd/1` for value types, schemas
   (generators named `Entity.name`), translations, context maps (`MapDoc`:
   contexts, arrows, translations, route equations, kernel flags), finite states
   with literal values (`Lit`) and homomorphisms. `Examples/Exchange.lean` tests
   the round trips through JSON text.
2. `Data.lean`: finite states (`FinState`), with `check` and its soundness into
   `Schema.State K S` (`toState`); the value-object condition
   (`checkValueObjects`, `toState_valueObjects`); homomorphisms (`FinHom.check`,
   `toHom`); and restriction on data (`FinState.restrict`), whose state is
   isomorphic to `restrictState` (`restrictIso`).
3. `Certificate.lean`: claims of well-formedness, acyclicity, validity of a
   translation, a gluing up to the order of lists (`checkSameUpToOrder`,
   `Schema.isoOfPerm`, `Gluing.isPushout_of_perm`), a state, a restriction and a
   homomorphism, each with a check and `checkClaim_sound`.
4. `csd-check` (`cli/CsdCheck.lean`) checks a certificate and reports each
   claim; `csd-export` (`cli/CsdExport.lean`) writes the example workspace. Both
   run with `lake env lean --run`: a compiled executable would compile Mathlib
   to native code. The evaluation trusts the compiler, and the output says so.
   Step 7 builds `csd-check` as a native executable instead.
5. `julia/`: Catlab 0.16.20 and JSON3. Schemas as acsets on a schema of
   schemas, gluing as an acset pushout with the union of equations, names that
   clash outside a kernel qualified with the context name, homomorphism search
   on the acsets of states, and restriction along image paths. `run.jl` writes
   a certificate of 32 claims; `test/` tests the round trips.
6. CI: the exported workspace matches the committed one, the Julia side runs
   and passes its tests, and `csd-check` accepts the certificate.

### 3. Strict integration along several inclusions

Done. A component of kernels and the contexts they link merges into one
context (`DDD/docs/approach.md`, section 8).

1. `Union.lean`: the union of a list of schemas, `Schema.glueAll`. The covering
   theorem: a schema covered by parts (`Schema.Cover`) receives a unique functor
   glued from functors out of the parts that agree where the parts overlap
   (`Cover.desc`, `leg_desc`, `desc_unique`). The parts of a union cover it when
   they give shared generators the same target (`Cover.glueAll`).
2. `Merge.lean`: a component (`ContextMap.Component`) is a list of members
   closed under the arrows out of them, with every kernel that has an arrow into
   a member among them. The condition, decided by `checkComponent`: along the
   list, each member shares entity types and generators with earlier members
   through a kernel that has them and includes into both, and each member after
   the first shares the value types with an earlier one through a kernel.
   Agreement then extends to all pairs (`pairwise_of_checkSpanning`).
3. The colimit: the glued schema category with the legs of the members is the
   colimit of `D` restricted to the members (`Component.isColimit`); for one
   kernel with two arrows it is the pushout of `isPushout_kernel`.
4. The merged map (`Component.map` on `Merged`): the component one context with
   its glued schema, each arrow into a member composed with the leg of the
   member (`Translation.comp`, `diagram_into`), the other arrows kept. Lax
   non-interference from a rank of the map (`Component.nonInterference`);
   strict non-interference for each leg by `checkFullyFaithful`
   (`leg_fullyFaithful`).
5. `Examples/Merge.lean`: the example map with the kernel Addresses, included
   into Orders, Shipping and Payments. The component of the two kernels and the
   three contexts passes the check with `decide`; its glued schema has 13 entity
   types; all five legs are fully faithful (`decide +kernel`); the merged map has
   four contexts and lax non-interference.

### 4. Attributed states

Done. Attributed states have all small limits and colimits with the values
fixed, and `Σ_T` on them exists under a condition on `T` that is also necessary
(`DDD/docs/approach.md`, section 9).

1. `StateLimits.lean`: morphisms out of a value type are identities
   (`Schema.eq_value_of_hom`); profiles, the values of an element along the
   morphisms to value types, preserved by morphisms of states
   (`State.Hom.profile_app`). The terminal state (all profiles) and the initial
   state (no entity, the values).
2. Limits of every small shape (`limitCone`, `limitConeIsLimit`): at an object,
   a profile and a compatible family of elements with that profile. Colimits of
   every small shape (`colimitCocone`, `colimitCoconeIsColimit`): the quotient of
   the elements of the members and the values, by the arrows of the diagram and
   the values of the members. `HasLimits` and `HasColimits`.
3. Shapes computed pointwise: the functor to entity-only states
   (`State.toEntity`) preserves connected limits and colimits, so pullbacks,
   pushouts, equalizers and coequalizers are pointwise; at an entity type,
   colimits of every shape are pointwise (`preservesColimitsOfShape_entity`). A
   pushout along a shared sub-state merges two states.
4. `StateSigma.lean`: the condition `Translation.AttrBijective` (for each object
   `a` and value type `v`, the functor of `T` is a bijection from `a ⟶ v` onto
   `T a ⟶ v`). Under it, `sigmaState` and `sigmaStateAdjunction`. Conversely,
   when every `K v` has two elements, a left adjoint gives the condition
   (`attrBijective_of_isRightAdjoint`): `Δ_T` then preserves the terminal state,
   and restriction of profiles along `T` is a bijection. The equivalence is
   `isRightAdjoint_restrictStateFunctor_iff`. A fully faithful translation
   satisfies the condition (`attrBijective_of_fullyFaithful`); a path to a value
   type that the source lacks refutes it (`not_attrBijective`).
5. `Examples/Sigma.lean`: `Σ_T` along Customers → Orders, Customers → Shipping
   and OrdersPL → Payments, from `checkFullyFaithful` by `decide +kernel`; none
   along OrdersPL → Orders (an order's status) or CatalogPL → Orders (a
   product's list price).

### 5. Phase 5: open systems

Done. Open schemas, machines on them and events along `J`
(`DDD/docs/approach.md`, section 11).

1. `Open.lean`: `OpenSchema I O`, a schema with interfaces `I` and `O` included
   by the empty translation and containing roots only. `X : I → M` and
   `Y : M → O` compose when they share only the names of `M` and the glued
   schema is well-formed (`Composable`); the composite glues their schemas along
   `M`, its legs are those of `X` and `Y` followed by the legs of the gluing, and
   its schema category is the pushout in `Cat` over `M` (`isPushout_comp`).
   Identities on interfaces (`OpenSchema.id`). Associativity (`assocIso`) and
   the identity laws (`compIdIso`, `idCompIso`) up to isomorphism of schema
   categories commuting with the legs, by pasting pushout squares in `Cat`.
2. `OpenMachine.lean`: a machine on `X : I → O` is a `Production.Machine` on the
   box of checked states of `I` and `O`, whose state is a checked finite state
   of the schema of `X` and whose view is its restriction to `O`. The serial
   wiring of machines on `X` and `Y` is a machine on the box of `X ∘ Y`
   (`OpenMachine.comp`); the machine on `Y` receives what the machine on `X`
   showed one step before (`comp_update`, `comp_run`). A state of the glued
   schema splits into parts that agree on `M` up to isomorphism (`split_agree`),
   and the composite shows what the glued state shows on `O`
   (`comp_view_split`). The conformist machine (`conformist`) refuses updates
   that fail the check. Serial composition is associative up to relabelling
   (`serialAssoc`).
3. `Events.lean`: `CSvc M c`, computations in the context `c` whose events each
   have a route of `J` to `c`; `emit`, `callAlong`, `call`. A `Projection` to
   the Showcase map turns them into `Svc` computations (`toSvc`, commuting with
   `pure`, `bind`, `emit`), and refutes routes between contexts whose domains
   no event reaches (`Projection.isEmpty_hom`).
4. `Examples/Open.lean`: Orders, Shipping and Payments as open schemas along
   Customers and Addresses; both composites of the three, checked with `decide`,
   and their isomorphism; the identity on Customers. The conformist machines on
   Orders and Shipping in series, with Shipping one step behind
   (`line_addresses`) and an update refused (`refused`). Events of the example
   map through `toDomains` (`invoice_domains`); no route from OrdersPL to
   Customers, and none from Payments to Catalog.

### 6. Aggregates as the unit of behaviour

Done. Option B, decided after phase 5 (see Decisions): the aggregate is the unit
of consistency of a step, and the rules across aggregates are found from the
schema and kept between steps (`DDD/docs/approach.md`, section 12).

1. `Aggregates.lean`: `Schema.allAggregates`, the aggregates of a schema and
   each entity type outside every aggregate as an aggregate of its own; every
   entity type belongs to exactly one (`exists_aggregate`,
   `eq_of_mem_entities`). The aggregate schema (`aggregateSchema`): the entity
   types of the aggregate with their generators, the entity types its
   references reach as identities, and the equations whose two sides are paths
   of it; it is well-formed (`aggregateSchema_wellFormed`). The equations
   across aggregates (`crossAggregateEqns`), and the internal schema, the
   schema without them (`internalSchema`), which the aggregate schemas cover
   (`aggregateCover`).
2. Consistency for attributed states: a state of the internal schema is a
   compatible family of aggregate states, by the covering theorem
   (`familyEquiv`); a state of the schema is a state of the internal schema that
   satisfies the equations across aggregates (`crossEquiv`); together,
   `contextEquiv`.
3. `AggregateMachine.lean`: the violations of a finite state, none exactly when
   the check passes (`violations_eq_nil_iff`). The state glued from a finite
   state of each aggregate (`glueFamily`): when each passes its own check,
   every violation is a reference that leaves its aggregate and finds no
   entity, or an equation across aggregates that fails (`violations_glue`).
   The parts of a checked state glue back to its normal form (`glue_parts`).
4. Machines: `aggregateMachine` takes a proposed state of its aggregate when it
   passes the check of the aggregate schema; `dispatch` runs machines side by
   side, one input at a time; `contextMachine` shows the violations of the
   glued state, all of them across aggregates (`contextMachine_across`).
5. `Examples/Open.lean`: Orders has four aggregates, and both of its equations
   cross them; the equation of Payments is internal to the payment aggregate.
   Removing Ada is a step of the customer aggregate that passes
   (`remove_ada`); the context reports the open reference of her order and the
   equation `billTo = customer.address` at it (`remove_ada_report`). A step
   that breaks a rule of its own aggregate is refused (`bad_address_refused`).

### 7. Native checker

Done. `csd-check` runs as native code (`DDD/docs/approach.md`, section 10).

1. `lakefile.toml`: the executable `csd-check`, with root `cli/CsdCheck.lean`,
   a default target. Its build compiles the C code of the 816 modules it
   imports, which Mathlib's cache provides, in about three minutes on four
   cores; the stripped executable is 171 MB.
2. On the example certificate, on four x86-64 cores: 0.3 s and 90 to 120 MB
   of memory across runs, against 205 s and 1.8 GB in the interpreter, with the
   same results;
   a false claim gives exit code 1, an unreadable file exit code 2.
3. CI: `lake exe csd-check` checks the certificate that the Julia side writes.
   `csd_check_arm.yml` builds the executable on `ubuntu-24.04-arm`, checks the
   committed certificate with it, and uploads the stripped executable with the
   certificate and their SHA-256 sums. On that runner (two cores) the build
   with Mathlib's cache takes about four minutes, and the stripped executable
   is 175 MB; it checks the certificate in 0.09 s with 110 MB.
4. `cli/android-test.md`: the test run of the aarch64 executable on an Android
   phone under Termux, through glibc-runner, with `cli/measure_check.py`, which
   checks the certificate and a copy with a false claim and reports time and
   memory. CI runs the same script on aarch64 and ships it in the artifact.
   Run on 2026-11-02 on an aarch64 phone with Android 14 and glibc-runner
   2.0-3, from the artifact of commit 20a91aa: the certificate in 0.19 s
   (0.13 s user) and 42 MB, exit code 0; the copy with a false claim refused
   with exit code 1; `RESULT: PASS`. The 42 MB are from the first line of
   that version of `measure_check.py`, which read the maximum resident memory
   over all child processes so far; its second line gave the larger of the two
   runs. The script now reads time and memory per run (`os.wait4`), and CI
   measures the stripped executable of the artifact, run directly: 110 MB on
   the runner against 42 MB on the phone, so the difference comes from neither
   stripping nor the measurement.

### 8. Problems and reports

Done. Failures one by one, for reports and editors (`DDD/docs/approach.md`,
section 10).

1. `Problems.lean`: `Schema.problems`, the failures of the conditions of
   `WellFormed`, thirteen kinds, each with the names it concerns; none exactly
   when `checkWellFormed` passes (`problems_eq_nil_iff`, one lemma per group of
   conditions). `Translation.problems`, the failures of `checkValid`: entity
   images outside the target, generators sent to paths that end elsewhere or are
   not paths, source images of equations, and equations whose images path
   equality does not show equal; none exactly when the check passes. A sentence
   (`describe`) and a `kind` for each problem.
2. `Report.lean`: problems as JSON objects with their kind, names and message;
   `Certificate.explain`, the problems of a failing claim, and
   `Certificate.result`, whether it holds by `checkClaim` and why not;
   `Certificate.report`. `MapDoc.certificate`, the claims of a context map
   document, and `MapDoc.report`, the results by context and by arrow.
3. `csd-check [--json] file.json` reads a certificate or a context map
   document; the text output lists the problems of each failing claim, `--json`
   prints the report. An unreadable file gives exit code 2.
4. `Examples/Problems.lean`: the problems of a schema that breaks every
   condition, of the two variants that break the aggregate rule, and of two
   translations into Payments, by `decide`; the report of `brokenMap` by
   `#guard`. `csd-export` writes `brokenMap` to `cli/test/broken-map.json`; CI
   checks that it is up to date and runs `cli/test/check_report.py` on the
   output of `csd-check --json`.

### 9. Model editor

Done, in the repository `csd-editor`. An editor of context map documents for
desktops and phones, served from the A52 over Tailscale.

1. A Python standard-library server stores each model as a context map document
   in a git repository, refuses a save on top of a newer version, and checks a
   document by running `csd-check --json` on it, through glibc-runner on the A52.
2. The editor edits contexts (entity types, references, attributes, equations,
   aggregates, value objects) and arrows (entity and generator images), carries
   renames through the model, and shows the problems of the report at the rows
   they name, in a problem list and in a diagram of each schema and of the map.
3. Its `deploy/deploy.sh`, run from the Pixel, takes the aarch64 `csd-check` from
   the artifact of `csd_check_arm.yml`.

Done when the editor runs on the A52: deployed on 2026-11-02 with the checker
of commit 2204184; the deploy's check of the example map passes (13 claims,
0.17 s). git is not installed on the A52, so models are stored without history
there until it is.

Items 10 to 17 follow the design review of 2026-11-04 (see Decisions). Their
order is 10, 11, 12, then 13 to 16, then 17: the import of Context Mapper
models comes early in a first version, so that real models exist for the larger
items, and again in full at the end.

### 10. Value types

1. `Values.lean`: the built-ins `datetime` (a date and a time of day, without
   time zone), `timestamp` (an instant, written in UTC), `time` (a time of
   day) and `duration` (days, hours, minutes and seconds, without months or
   years), and `optional v`, whose values are absent or a value of `v`. Two
   absent values are equal; `optional (optional v)` is refused.
2. One list of value types per context map document, shared by all contexts:
   enumerations with their values, and named types over a built-in. A named
   type is a type of its own. An undeclared `named n`, an enumeration value the
   list lacks, and a literal that does not parse as its type are problems.
3. Normal forms: each value type has a function that parses a literal and
   prints its normal form: decimals without trailing zeros or a leading `+`,
   timestamps in UTC with `Z`, seconds always written, fractions of a second
   without trailing zeros, UUIDs in lower case, durations with hours below 24
   and minutes and seconds below 60. `FinState.fromJson`, the editor and the
   import normalize what they read and refuse only literals that do not parse,
   so equality of literals is equality of values. The normalizers belong to the
   reader, as the JSON parser does, and are tested on examples.
4. `Lit` gains `null`; `Examples/Values.lean` interprets the new types, with
   `DecidableEq`.
5. The editor edits the list of value types and the new types; the Julia side
   reads and writes them.

Done when a map document with each new type, an enumeration and optional
attributes passes `csd-check` and the Julia certificate covers it; a literal
written in another form is normalized, and one that does not parse is a
problem.

### 11. Schema structure

1. Value objects: identified by all their fields, attributes and references
   (`State.ValueObjects`, `checkValueObjects`, `toState_valueObjects`). A value
   object needs one field; the problem `valueObjectAttrs` becomes
   `valueObjectFields`.
2. Ownership as a tree: the ownership reference of a member targets the root or
   another member of the same aggregate, and following ownership references
   from any member reaches the root without a cycle (`agg_owner`, a new
   condition, the problem `ownerCycle`). The boundary rule is unchanged.
3. Keys: a schema lists keys, each an entity type and a set of its own
   attributes and references. `State.Keys`: two entities that agree on a key
   are equal; `checkKeys` decides it on finite states and is sound for it.
   Value-object identity is the key of all fields. A key that names an unknown
   field is a schema problem. `glue`, `glueAll`, `qualify`, `aggregateBase` and
   `checkSameUpToOrder` carry keys as they carry value objects.
4. Subtypes: an entity type with an is-a reference to its supertype that is a
   key on its own. Inherited fields are reached through it.
5. The editor edits keys and the new ownership; the Julia side carries keys.

Done when an example with a value object with references, a nested aggregate,
an intermediate entity type with the key {owner}, one with the key
{owner, item}, and a subtype passes, and the problems of a broken variant are
checked by `decide`.

### 12. Context Mapper import, first version

In `csd-editor`: a parser, in Python with the standard library only, for the
part of the Context Mapper language that csd reads. It produces a context map
document and a report of what it dropped or guessed; the editor checks the
document with `csd-check` as any other model.

- Bounded contexts, aggregates and entities become contexts, aggregates and
  entity types. `Date`, `DateTime` and `Timestamp` become `date`, `datetime`
  and `timestamp`; the report notes that a Java `Date` holds an instant.
  `nullable` attributes become `optional v`; enums become enumerations of the
  list of value types; `key` attributes become keys.
- References stay references. A containment list inside an aggregate becomes
  the reversed ownership reference; any other collection becomes an
  intermediate entity type with the key {owner, item}, and a `nullable`
  reference one with the key {owner}.
- `extends` becomes an is-a reference with its key; abstract and disjoint
  hierarchies are reported.
- Value objects become owned members; records come with item 17.
- A shared kernel becomes a kernel context `A_B_Kernel` holding what both
  contexts declare alike: entity types with the same name, their fields with
  the same name and type, and the references whose targets enter. A name
  present in both with another type stays out and is reported.
- An upstream-downstream relationship becomes a published language per
  distinct set of exposed aggregates, with their roots, included in the owner
  and translated name for name into each consumer. Without
  `exposedAggregates`, the published roots are the upstream roots that the
  downstream declares by name; when there are none, the relationship is a
  label. Conformists and anti-corruption layers start alike; open host
  services and partnerships are labels.
- Domain events, services, operations and use cases are reported.

Done when the example models of Context Mapper import into documents whose
remaining problems are listed in the report, with tests in the editor's CI.

### 13. Category of value types

1. The value types form a category, presented by conversions: tables between
   finite types (enumerations and `bool`) that cover every source value;
   coercions between a named type and its base, both ways; the built-ins
   `timestamp → datetime`, `timestamp → date`, `timestamp → time` (in UTC),
   `datetime → date`, `datetime → time`, `int → decimal`, and every type to
   `string` (its normal form); `some : v → optional v`, and the lift
   `optional c` of each conversion `c`; record types, products of value types,
   with their projections. No user-written functions.
2. Equations: coercions are inverse; a path of tables equals the table it
   computes; lifts preserve composition and `some` commutes with them;
   `timestamp → datetime → date = timestamp → date`, and the same for `time`;
   a coercion followed by `string` is `string`. Path equality rewrites to a
   normal form; an equation outside the list is not derived.
3. Every schema category contains the category of value types, and
   translations are the identity on it. The interpretation `K` is a functor
   that satisfies the equations and sends records to products; the general
   theorems hold for every such `K`. Attributed states are the states that
   agree with `K` on the value types.
4. The results that use `Schema.eq_value_of_hom` (morphisms out of a value type
   are identities) are proved again: limits and colimits of states
   (`StateLimits.lean`), `Σ_T` (`StateSigma.lean`), path equality
   (`PathEq.lean`), and the evaluation of finite states (`Data.lean`).
5. The list of value types declares conversions and records; record literals
   are JSON objects with normalized fields. The Julia side evaluates
   conversions on normal forms.

Done when the existing results hold over the category of value types, an
example uses each kind of conversion and a record, and the Julia certificate
covers it.

### 14. Translations that convert, keys through restriction and gluing

1. A translation may send an attribute to a path that ends in conversions,
   including a translation out of a published language into its owner.
2. Normal form: a translation that is injective on entity types factors as an
   inclusion into a definitional extension of its target, one derived
   generator `g` with the equation `g = T g` per generator of the source; the
   extension presents an isomorphic category. Gluing, open schemas and the
   roots-only check apply to the normal form. A translation that sends two
   entity types to one has no such normal form and is not glued along, nor
   does a translation that sends an attribute to a path ending in conversions:
   its extension would need an equation that ends in conversions, which schemas
   do not have (Conditional). States and data restrict along it.
3. `KeysKept T`: for each key `(e, F)` of the source, the target has a key on
   `T e` whose fields are images `T f` of fields in `F`, or a field of `F` goes
   to the empty path. The restriction of a keyed state is keyed
   (`restrictState_keys`, `restrict_checkKeys`); an arrow that fails the
   condition has the problem `keyNotKept`.
4. A glued state satisfies the keys of the parts exactly when its restrictions
   do; `Gluing.stateEquiv` and `familyEquiv` restrict to keyed states.

Done when the example map publishes a converted field through the translation
of its published language into the owner, the normal form is proved to present
an isomorphic category, and restriction and gluing keep keys.

### 15. Closure: Σ and merges that respect keys

1. The closure of a finite state identifies the entities that agree on a key,
   then what they reference, until nothing changes. It fails when it identifies
   two distinct values. A state is consistent when its closure does not fail.
2. Keyed states are reflective in the consistent states, with the closure as
   the reflection.
3. Merges: the pushout of states along a shared sub-state, then the closure;
   when it is consistent, it is the pushout among keyed states, and otherwise
   no keyed state receives both sides. `Σ_T` on keyed states: the closure of
   `Σ_T X`, left adjoint of `Δ_T` on the states whose `Σ_T X` is consistent,
   under `AttrBijective`. `Σ_T` is along translations without conversions; from
   an owner to a consumer, a state goes by `Δ` along the owner's translation,
   which may convert, and by `Σ` along the consumer's.
4. Limits of non-empty diagrams preserve keys; the terminal state does not
   satisfy them in general, so `isRightAdjoint_restrictStateFunctor_iff` has no
   counterpart for keyed states.

The closure is defined on attributed states and carried to states with
conversions by `VState.equivalence`, as limits and `Σ_T` are; `VState.Keys` is
the condition of `Keys.lean` on the restriction to `S.cat`.

Done when an example merges two states by a natural key, another merge fails
on two distinct values, and the universal properties are proved.

### 16. Event types

An event type is a schema with one entity type, identified by all its fields,
with references to roots of the published language; it is published and
translated with the published language. An occurrence is a one-entity state of
the event schema whose references resolve in the current state of its context.
Machines emit occurrences, `Events.lean` routes them along `J`, and states do
not store them.

Done when an example context publishes an event type, a consumer receives an
occurrence through a translation, and an occurrence with a dangling reference
is refused.

### 17. Context Mapper import, full version

Value objects without references become record types; domain events become
event types of their context, published when their aggregate is exposed, and
references from an event to anything but a root are reported. Models imported
with item 12 are imported again.

Done when the example models of Context Mapper import with records and event
types.

### 18. Behaviour, a toy model

A context's behaviour is described by the states it can be in and which of them
it can reach, not by the function that computes a step. An abstract state space
is a finite preorder of reachability; propositions over it are the sets closed
under reachability, with Kripke semantics, the propositions of the internal
language of its copresheaves. The published language, the owner and a consumer
are three such spaces with two maps, glued asynchronously (the comma) or
synchronously (the pullback).

Done when an example owner, published language and two consumers, one that
follows the published language and one that does not, are glued both ways, and
the difference shows in formulas checked with `decide`: consistency restored or
not, safety kept or not, the owner narrowed or not. Then types: quantifiers over
the entities that exist, and families of aggregates, for which reasoning per
aggregate is complete unless a rule across them narrows the family.

### 19. Behaviour over a schema

The types of item 18 are given by hand. Over a schema they come from it: the
entities of an entity type that exist, the occurrences of an event type emitted
so far, so that the schema of a context is the signature of the language and a
policy reads "for every occurrence of `OrderPaid`, a shipment of its order
remains reachable". Abstract states become conditions on the finite states of
the schema, and a translation gives the map between the state spaces of two
contexts.

Done when Orders and Payments of the examples, with OrdersPL, are glued as in
item 18 from their schemas, and a policy over an event type is checked in both
gluings.

### 20. Behaviour along time

The state spaces of items 18 and 19 keep which states are reachable, not the runs
that reach them. The runs of the steps, with the steps that are fair declared,
let a policy say that something is inevitable and not only that it remains
possible. Two semantics relate the language to topos theory: Kripke–Joyal for
the presheaves on a state space, which proves the correspondence stated in item
18, and Beth for the sheaves on the tree of runs, where a set of fair runs gives
a Grothendieck topology.

Done when the policy of item 19 has a liveness counterpart checked on the
example, with a counter-example without the fairness assumption, and both
semantics are proved for the formulas of item 18.

### 21. Lifecycles in the exchange format, csd-check and csd-editor

A map document declares, for a root of a context, a lifecycle: its stages, the
attribute of a value type whose values they are, the steps between them, and
which steps are fair; for a published language, which arrows glue
asynchronously; and policies over its event types, as formulas of the language
of item 18, and liveness policies as in item 20. `csd-check` checks the claims
per aggregate, which items 18 to 20 make complete for independent aggregates:
that the steps generate the order, that a consumer follows, that a policy holds
in every state of one aggregate, that a condition is inevitable under the
declared fairness. csd-editor edits lifecycles and policies with the schema of
their context.

Done when the example map carries the lifecycle, the fair steps and the policies
of `Examples/OrderLifecycle.lean` and `Examples/Liveness.lean`, `csd-check`
reports them, and a consumer that does not follow is reported.

### 22. Behaviour over the whole map

The gluings of item 18 join an owner and one consumer. A published language read
by several consumers, and consumers that publish in turn, form a diagram of state
spaces: the parts, one lifecycle per context linked to an entity type, and for
each arrow out of a published language into a consumer, the owner's map and the
consumer's map to the published stages. The states of one aggregate of the whole
map are the families of stages, one per part, whose view along each arrow is at
or behind the publication when the arrow glues asynchronously, and equal to it
when it glues synchronously: the limit of the diagram, lax along the asynchronous
arrows. Its restriction to one arrow is the comma or the pullback of item 18,
and a diagram of one arrow has the space of that gluing. A step of the whole map
is a step of one group of parts glued synchronously, which move together, the
others standing still; for one arrow these are the steps of `comma.step` and
`pullback.step`.

A policy over a pair and the same policy over the whole map differ where the
whole map narrows the pair. Safety carries over: a condition that holds from a
state of the pair on holds from every state of the whole map above it
(`Formula.pull_always_le`). Where the restriction follows, every formula of the
propositional language says the same in the whole map as in the pair. For a
published language with its owner and consumers, the restriction to one consumer
follows when every other consumer glued synchronously follows, so asynchronous
consumers never narrow each other. Otherwise the whole map can stop the owner
where no pair does: two synchronous consumers that each follow a different branch
of the published stages.

A policy of a published language names one of its entity types and states a
condition across the parts linked to it: "no shipper ships an order that another
shipper has seen cancelled", or along a chain, "a customer is notified only of
shipments of paid orders" through Orders, OrdersPL, Shipping, ShippingPL and
Notifications, two contexts that no arrow glues directly. The parts are the
lifecycles connected to the owner's root through publishing and consuming arrows,
at most one per context, so that conditions name parts by context as in item 21.

Done when a module defines the diagram, its space with the projections and the
restrictions to arrows, and its steps, and proves the universal property of the
lax limit, the space of a diagram of one arrow, the transport of formulas along a
restriction that follows and the condition for a published language with several
consumers; an example shows two synchronous consumers that narrow the owner and
two asynchronous ones that do not, with formulas checked with `decide`; the
format, `csd-ddd/5`, carries policies of published languages, and `csd-check`
checks them on the states of one aggregate of the whole map, on a map with two
consumers of a published language and a chain, including a failing policy
reported with its state across the parts; and csd-editor edits these policies and
draws the states of the whole map.

### Conditional

- Names as indices instead of strings in the checkers, with a lemma relating
  the two, if a check on a larger model exceeds the time CI allows. The strict
  non-interference checks of the examples take 14 to 22 seconds of kernel time
  each.
- Path equality for schemas with both cycles and equations, from a rewriting
  system supplied as a certificate, if a model needs it. It is not part of
  phase 4.
- Equations whose sides end in conversions, if a model needs an equation on a
  field of a record (`currency = total.currency`) or a merge or an open schema
  along a translation that converts. `Schema.vrel` takes them as they are. The
  results proved on `Schema.cat` then hold for the attributed states that
  satisfy them, a full subcategory, through which limits, `Δ_T` and data gluing
  carry over; colimits need a proof, and `Σ_T` a new condition. Path equality is
  decided by substitution when each such equation defines one attribute, and is
  only sound in general: using `p ; c = q` from right to left asks whether a
  path of conversions factors through `c`, which for tables depends on the
  tables of the list. Gluing leaves the defining form: an equation of the other
  part on the defined attribute becomes a general one. Before item 15 if it is
  taken, so that the closure is proved once.
- Checking functions in modules apart from their soundness proofs, so that
  `csd-check` imports neither the proofs nor Mathlib's category theory, if the
  size of the executable or the time of its first build matters, for example on
  a device with little storage.
- Keys in the check of a machine step (`CheckedState`, the aggregate machines),
  when the machines are next worked on.
- A family of states with a morphism `Δ_f X_d ⟶ X_u` for each arrow as a functor
  on the lax integration, if states of a whole map are needed; `Translation.Conforms`
  is the condition for one arrow.
- Agreement up to renumbering, from two inverse homomorphisms, if data of two
  contexts must agree without numbering the shared entities alike.
- The closure on the Julia side, with a certificate claim for merges, if merging
  data across contexts happens in Julia or states grow large. `FinState.closure`
  compares every pair of entities of a type at each step.
- That `FinState.closure` never answers `undetermined`, if a tool depends on the
  answer: the merges stop at a fixed point within as many steps as there are
  entities, and the quotient then passes its checks.
- Pushouts of finite states along a shared state, if two data sets must be merged
  along entities that no key identifies.
- Durations, if a policy must act within a number of steps or a time. The runs
  of item 20 count steps, but no formula refers to them; sheaves over intervals
  of time glued along overlaps longer than an instant would.
- Fair runs from every state of a finite space, so that `not_not_iff_inevitably`
  holds without its hypothesis, and the completeness of `stuck`, whose states
  left contain a set closed under fair steps around which a fair run can cycle;
  if a model needs the converse or a counter-example from the check.
- Beth semantics for the formulas that change space (`pull`, `ex`, `all`), along
  the maps of trees of runs that a map of state spaces with its steps induces, if
  a policy along a translation must be read over runs.
- States glued up to isomorphism of their restrictions, the descent condition of
  a stack and the weak form of `Gluing.stateEquiv`, when the data states of item
  19 must agree without numbering the shared entities alike; see agreement up
  to renumbering above.

Dependencies: item 3 uses the composite translations of item 1; phase 5 uses
the gluing along a kernel and the finite states of phase 4; item 6 uses the
covering theorem of item 3 and the machines of phase 5; item 7 uses the
certificates of phase 4, and item 8 the certificates and the executable of
item 7. Items 1 to 22 are done. Item 12 uses items 10 and 11; item 13 uses the list of value types of item 10; item 14 uses
the keys of item 11 and the conversions of item 13; item 15 uses items 13 and
14, so that the closure is proved once, on attributed states, and carried to
states with conversions by their equivalence;
item 16 uses value-object identity and records; item 17 uses items 12, 13
and 16. Item 18 uses none of the others; item 19 uses item 18, the finite
states of phase 4 and the event types of item 16; item 20 uses item 18, and its
example item 19; item 21 uses items 19 and 20 and the format and checker of
items 7 and 8; item 22 uses items 18, 20 and 21.

## Decisions

Phases 0 to 3:

- Julia code: this repository, in `julia/`.
- Library: a separate `lean_lib`, `DDD`. The core modules share the namespace
  `DDD`; each example module has its own.
- Attributes: in schemas from phase 1; attributed states in phase 3.
- Interpretation of value types: a parameter `K` of the state layer, not part
  of the core. Representations matter only for checks on concrete values and
  for the exchange format, so they live with the examples and with the
  exchange format (`Lit` in `Json.lean`).
- Amounts: `Decimal`, not `ℚ`. Every value has a finite decimal notation, as
  amounts do; `ℚ` would admit `1/3`.
- Entity-only and attributed states are separate types; data gluing for
  attributed states is derived from the entity-only case, since the legs send
  value types to themselves.
- Acyclic: no path has more generators than there are entity types. This is
  the finiteness `pathEqAcyclic` needs, and it is decided by enumerating paths.

Decision review after phase 3:

- Integration: lax by default. Strict integration merges only along the
  inclusions out of contexts marked as kernels; anti-corruption layers,
  conformists and published languages stay lax. Merging along every inclusion
  would chain merges through shared contexts, and merging along
  anti-corruption arrows would collapse entity types.
- Kernels: a shared kernel is a context of `J` with an inclusion into each
  context that shares it. In the example, Orders and Shipping share the
  Customer/Address kernel, and the Orders → Shipping translation is removed.
- Published languages: a downstream context sees only what its upstream
  publishes. A published language is a context of `J`, included in its owner
  and translated into each consumer; translations stay total on what they
  translate, and unlisted names keep their names. Published languages contain
  aggregate roots only, so cross-context references target roots.
- `J`: the free category on the arrows, quotiented by declared equations
  between routes. Diamonds whose routes deliver the same upstream concept are
  declared; diamonds whose routes carry different roles stay free; cycles are
  not declared. `D` must respect the declarations: a proof obligation now, a
  decidable check on composite translations later.
- Attributed states: a specified bijection between the set at each value type
  and `K v`, instead of an equality of types.
- Scale: tens of entity types per context. `decide` and `decide +kernel` for
  the examples, with classes of equal paths computed once per source; beyond
  that, `native_decide` or `csd-check`, each use marked. No rewriting-system
  certificates in phase 4.
- Gluing: along a kernel that both schemas include with the same names, and
  that is all they share. Names that clash outside the kernel are an error
  that the check reports; Julia qualifies them with the context name before
  gluing (phase 4). Inclusions that rename are not covered.
- Value types: `int`, `decimal`, `string`, `date`, `uuid`, `bool`, and
  project-defined `named n`, interpreted by `K`. No operations on values.
- Value objects: an entity type can be marked as a value object, identified by
  its attributes; the condition is checked on finite states
  (`checkValueObjects`, phase 4).
- Generators: identified by source entity type and name. In the phase 4 JSON a
  generator is named `Entity.name`; a qualified clash becomes, for
  example, `Customer.Orders.createdAt`.

Next step 3:

- Components: a component is given as an ordered list of members with the
  arrows out of its kernels, and is merged as a whole. Several components are
  merged one after the other.
- Sharing: along the list, each member shares a name with an earlier member
  through a kernel that has it, instead of every pair through a common kernel.
  Chains of kernels pass; kernels that overlap, as Customers and Addresses do,
  need not include into each other.
- Arrows out of a component: none. A translation out of a member is not a
  translation out of the glued schema; a merged context serves others through
  its published languages, which stay outside.
- The merged map declares no equation between routes.
- The binary gluing of `Glue.lean` keeps its own proof, on which data gluing
  rests; the covering theorem of `Union.lean` covers any number of parts.
- Julia: the Julia side glues the two targets of each kernel of the exchanged
  map; `Examples/Merge.lean` extends that map in Lean only.

Next step 4:

- Limits and colimits are constructed, not taken from an equivalence with a
  slice or coslice of `S.cat ⥤ Type`; the constructions give the entities at
  each object directly.
- The value-object condition stays a separate predicate on states
  (`State.ValueObjects`); limits and colimits are of states without it.
- The condition for `Σ_T` quantifies over all objects of `S`, value types
  included, where it always holds. It is necessary when every `K v` has two
  elements, which holds for the `K` of the examples (`Examples/Sigma.lean`).
- No check decides the condition. It is proved from `checkFullyFaithful`, which
  is stronger, and refuted from a path to a value type that the source lacks.

Phase 5:

- Composition of open schemas uses the binary gluing of `Glue.lean` with the
  shared interface as kernel; components and the covering theorem of item 3 are
  not needed for it.
- Associativity and identities are isomorphisms of schema categories, derived
  from the pushouts, not equalities of presentations: the glued presentations
  list names in different orders.
- Machines: the state of a machine is a checked finite state of the schema of
  a context, not an attributed state of an aggregate schema as planned.
  Production's machines have states in `Type`, attributed states live in
  `Type 1`; `FinState.toState` connects the two. Statements about the glued
  schema are up to isomorphism of attributed states.
- Machines compose by the serial wiring of `Production`, in which the downstream
  machine sees the upstream one step late. Machines on open schemas therefore
  have no identity for this composition; associativity holds up to relabelling
  the states.
- Events: a context-level service type in `DDD`, with a projection to the
  domain-level `Svc` of the Showcase module, which stays unchanged.

Revision after phase 5:

- Normal form: a finite state is normalized by restriction along the identity,
  which lists the names of the schema in its order; machines that keep their
  state in normal form compare states as data.
- Qualified names: entity types and generators outside the interfaces get the
  prefix `p.`, as the Julia side does for clashing generators; the Julia side
  still reports clashing entity types instead of qualifying them. The checks
  of a qualification (well-formedness, validity both ways, composites, legs)
  run per use with `decide` (`checkQualify`); no general lemma shows that
  qualification is always an isomorphism.
- Aggregates (option B of three): a step of a machine changes one aggregate and
  is checked against the schema of that aggregate; the rules across aggregates
  are found from the schema and reported between steps, for policies to
  restore. The context as the transaction (A) is stricter than DDD and makes
  every rule between aggregates transactional. Rules declared in the schema (C)
  would change the schema, the exchange format and the Julia side, and move the
  equations across aggregates to policies; it can follow if declared policies
  prove useful.

Next step 6:

- Entity types in no aggregate are aggregates of their own, so the aggregates
  cover every entity type.
- An aggregate schema holds the entity types its references reach as
  identities, with no generators. An equation is internal when its two sides
  are paths of an aggregate schema, so an equation whose sides end at an
  identity is internal: `invoice = payment.invoice` of Payments compares two
  invoice identities that the payment aggregate holds. The plan and the
  decision counted it as an equation across aggregates; only the two
  equations of Orders are.
- Identities: in a finite aggregate state, the number of entities of an
  identity bounds the references to it. The glued state takes the entities of
  each entity type from the aggregate it belongs to, so a reference beyond
  that number is dangling. For attributed states, `Compatible` asks the
  stricter condition that the aggregate states agree on the identities.
- Entities are numbered: removing an entity renumbers the later ones of its
  aggregate, and the references of other aggregates are not renumbered.
- The context machine takes one command at a time, addressed to one aggregate
  (`dispatch`), not the product of inputs of the side by side wiring of
  `Production`.
- The equations across aggregates are not checked inside a step, and the
  context does not refuse a step that breaks one; the policies that restore
  them are not modelled.

Next step 7:

- The executable links every module the checker imports, Mathlib's included.
  Speed does not require separating the checking functions from their proofs:
  the interpreter's 205 s were evaluation, not the size of the import closure.
  The separation stays a conditional item.
- `csd-check` is a default target, so `lean-action` builds it and caches its
  compiled modules; `csd-export` stays interpreted.
- The aarch64 build runs on pushes that change `cli/`, the Lean files of `DDD/`,
  the committed certificate or the build configuration.

Next step 8:

- Whether a claim holds is decided by `checkClaim` alone; problems explain a
  failure. For well-formedness and translations the problems are complete: none
  exactly when the check passes. For the other claims the report lists the
  parts of the check that fail.
- The problem lists follow the conditions of the checks, group by group, so each
  lemma is proved per group against the conjunct of the check.
- A context map document is checked through a certificate derived in Lean, so
  the claims of a map are defined next to the checks, not by the tools that call
  `csd-check`.
- Problems carry names (entity types, generators as `Entity.name`, equations as
  data), not positions in lists, so an editor can locate them in its own
  document.
- `Report.lean` does not explain a failing state violation by violation:
  `FinState.violations` is defined with the aggregate machines, which import
  `Production`.

Design review after step 9 (2026-11-04), for items 10 to 17:

- Context Mapper: `csd-editor` is where models live. A `.cml` file is imported
  once per model, and the import reports what it drops or guesses; there is no
  export to Context Mapper. Each adaptation of csd is judged by what csd needs,
  not by parity with Context Mapper. Since csd-editor b6afc25 (2026-11-30), a
  model imported from Context Mapper keeps its `.cml` source and is changed
  through it (Status, after step 17); a model without a source has no export.
- References: total functions. Optional and many-valued references are
  intermediate entity types; keys give "at most one" and "no duplicates". An
  optional flag on references can follow as notation over a link with the key
  {owner}. Partial functions as the target of states would change the whole
  state layer.
- Value objects: identified by all their fields, attributes and references. A
  value object made of attributes only becomes a record value type (below).
- Ownership: a tree that reaches the root without cycles, instead of one
  reference to the root per member; nested aggregates need no composite
  reference.
- Value types: one list per model, shared by all contexts, with enumerations
  and named types over a built-in, matching the single interpretation `K` of
  all contexts. One list per context would need conversions to relate two
  definitions of the same name.
- Built-ins: `datetime`, `timestamp`, `time` and `duration`. A duration is an
  exact length; months and years have no fixed length and go through named
  types.
- Values: normalized when read, so that equality of literals is equality of
  values; only literals that do not parse are refused. Normalization drops the
  offset of a timestamp and the scale of a decimal; when they matter, they are
  separate attributes or types.
- Optional attributes: the value type `optional v`, so that the rule that
  translations leave value types unchanged also covers optionality. Two absent
  values are equal, unlike `NULL` in SQL.
- Keys: a key is a family of fields that is jointly monic in every state, a
  condition of a finite-limit sketch. Keys are checked on states, kept by
  restriction under `KeysKept` and by gluing, and the closure gives `Σ_T` and
  merges that respect them. With free values the keyed states are reflective;
  with the fixed values of attributed states, the closure fails when it
  identifies two distinct values, so `Σ_T` and merges are defined on
  consistent states only. Machine steps do not check keys in this round.
- Subtypes: an is-a reference that is a key on its own; a subtype is a
  subobject of its supertype. Copying inherited fields would lose the identity
  shared with the supertype; one entity type per hierarchy would lose typed
  references to subtypes.
- Conversions: the value types form a category whose arrows are conversions,
  and `K` is a functor. It comes before the closure, so that the closure is
  proved once.
- Direction of arrows: a published language is the apex of a span of views,
  into its owner and into each consumer, and either leg may convert. States
  that agree on it are the states of the pushout, for any functors. Coarsening
  happens on the leg whose context is finer; a consumer that needs less than
  what is published gets its own published language. Which side is
  authoritative belongs to the dynamics, not to this structure, so the arrows
  keep their direction.
- Normal form of translations: any translation may convert, and csd computes
  with its normal form, an inclusion into a definitional extension of the
  target. Gluing and open schemas stay defined on inclusions.
- Kinds of conversion: tables, coercions, a fixed list of built-ins, `some` and
  lifts, projections of records. Expressions written by users would make
  equality of conversions undecidable.
- Equality of conversions: a fixed list of equations, each proved for the
  interpretations, decided by rewriting. Equality as functions would make the
  schema category depend on one interpretation; with the list, the theorems
  hold for every interpretation that satisfies it.
- Events: an event type is structure, a small schema published and translated
  with the published language; an occurrence is dynamics, emitted by machines
  and routed by `Events.lean`. States do not store occurrences; an
  event-sourced context models its log with ordinary entity types.
- Partnership: a label on the map, with no arrow in `J` and no check. Shared
  data between partners is a context included in both; arrows both ways would
  give `J` a cycle and the map no rank.
- Imported shared kernels: what both contexts declare alike. The merge check
  reports a wrong guess as a clash instead of merging it.
- Imported published languages: without `exposedAggregates`, the upstream roots
  that the downstream declares by name, the same rule as for kernels.
- Imported value objects: records when they have no references, owned members
  otherwise. A value object made of attributes is a set of tuples of values; an
  entity type would add identities and unused tuples.
- The importer: Python with the standard library, in the editor server. It runs
  where the editor runs, needs no install, and anything it does not read goes
  into the report. The grammar of Context Mapper through its Java tooling would
  need a JVM on the server.
- Order: value types and schema structure first, then a first import, then the
  category of value types, translations that convert, the closure and event
  types, then the full import.
- Julia: follows the format, computes restriction with conversions and gluing,
  and does not compute the closure; Lean is its only implementation.

Next step 11:

- Keys are declared on an entity type with at least one field, each a generator
  out of that entity type. `Schema.allKeys` adds the key of all fields of each
  value object and the key of the is-a reference of each subtype, so the three
  are one condition on states and one check.
- Subtypes are an annotation that names the is-a reference; its key is implied,
  not declared. A subtype may have several supertypes, and cycles of is-a
  references are not refused: with the keys, the references of a cycle are
  bijections.
- Ownership: the condition follows ownership references from each member at
  most as many times as the aggregate has members, and asks that this reaches
  the root. A cycle never reaches the root, and a chain without repetition is no
  longer than the members, so the condition says that the ownership references
  form a tree; the second fact is not proved.
- The claim `state` checks the keys in place of the value-object condition. A
  report names each pair of entities that agree on a key (the problem `key`);
  `valueObjectAttributes` is now `valueObjectFields`, and `ownerCycle`,
  `keyEntity`, `keyEmpty`, `keyField`, `subtypeEntity` and `subtypeReference`
  are new.
- Orders declares the keys `{order, product}` of its lines and `{sku}` of its
  products, so the gluing of the example map carries keys and the Julia side
  is tested on them. `Examples/Structure.lean` has the other cases of the item,
  and the workspace carries its schema and a state as a sample.

Next step 12:

- Containment: a reference to a member of the same aggregate that nothing else in
  the aggregate refers to. It becomes the ownership reference of the member,
  reversed, or the member's own reference back to the container when it has one;
  a single one gives the key `{owner}`, so "exactly one" becomes "at most one".
  A member that nothing contains is owned by the root, through its reference to
  the root when it has one.
- A value object that another aggregate refers to stays outside aggregates: it has
  no identity to keep inside one. Entities stay members, and references to them
  from outside their aggregate are the problems `csd-check` reports.
- A reference to an object of another context gives the referring context an
  entity type of that name without fields; a published language into that
  context gives the entity types the import added the published fields.
- Domain events and commands inside aggregates become entity types; item 17 makes
  them event types. Basic types become value objects. A type name that is neither
  built in nor an enum becomes a named type over `string`.
- A Java `Date` becomes `date` and `double` becomes `decimal`, each reported.
- The editor's CI fetches the examples of Context Mapper at a fixed commit rather
  than copying them into the repository.

Next step 13:

- The category with conversions of a schema is a quotient of the paths on its
  objects, value types included, by the equations of the schema and the instances
  of `Basic` at value types; the category of value types is that of the schema
  without entity types. `Schema.cat` stays as it is, with its results, and
  `vinc` includes it.
- States with conversions are not developed again: in a well-formed schema they
  are equivalent to attributed states, since every conversion of an attribute
  value is determined by the value. Limits, colimits, `Σ_T` and data gluing carry
  over through the equivalence.
- A conversion is named, and its name determines it at its source, in the order
  `some`, `string`, built-ins, coercions, tables, fields; soundness keeps the
  names apart (a table is not named after a built-in, a declared type or `some`;
  a field is not named `some` or `string`). A coercion out of a named type is
  named after its base (`decimal`), one into a named type after the named type
  (`Money`). At a named type over `string`, `string` is the coercion to the base.
- Records: a field has an admitted type that is not a record, optional or not;
  `string` gives the fields as text, `{city: Bern, street: …, zip: null}`. The
  lift of a field exists when its type is not optional.
- Tables: between `bool` and the enumerations, with a row for each value of the
  source. A named type over `bool` is not finite and has no tables.
- Path equality rewrites left to right on a stack. A run of tables is compared by
  the function it computes on the values of its source, so the table equations
  are decided without listing paths. Only soundness is proved: a claim whose
  paths are equal but whose normal forms differ fails.
- `Interp.RecordsAreProducts` is a condition on interpretations, not a field: no
  theorem needs it.
- `TypeList.applyLit` is the semantics of conversions on literals that Lean and
  the Julia side share; the claim `conversion` compares the two. It is not shown
  to be an interpretation.

Next step 14:

- Completeness holds for a sound list of value types. A reduced stack has no step
  that reduces with the stack below it; the two sides of each equation give
  equivalent reduced stacks, and at an optional type the stack is the lift of a
  stack of plain types on a stack that pushes there do not reach. Out of an
  entity type, a path is its part in `S` and conversions, and each rewrite
  changes one of the two, so `pathEqV` is complete wherever `pathEq` is.
- The literal interpretation has as values the literals that fit a type, not
  only those in normal form: the equations need the shape of a literal (text,
  an integer, the fields of a record, more than ten characters in a timestamp),
  not its normal form. That a conversion keeps normal forms is not proved.
- The date, time and date and time of a timestamp are computed on the list of
  characters of its text, where the facts the equations need hold.
- `D` of a context map goes to the categories with conversions, so that an arrow
  may convert. Strict integration and merges keep the schema categories: the
  arrows they use are inclusions out of kernels, valid without conversions by the
  faithfulness of `Schema.vinc`, and `vinc_diagram_map` relates them to `D`. That
  the glued category with conversions is the pushout of the categories with
  conversions is not proved.
- The claim `restriction` has two meanings: along a valid translation, the state
  of the result is `Δ_T` of the state; along a translation that converts, the
  states are read in the literal interpretation, which needs the literals to fit
  their types.
- The normal form is checked, like the qualification of `Rename.lean`: the
  isomorphism of the extension with the target is proved for each translation
  that passes `checkNormalForm`, not for all injective translations. Well-formedness
  of the extension depends on the target: a derived reference into a member of an
  aggregate from outside breaks it, and a derived name may clash with a generator
  of the target.
- `KeysKept` is decided on the names of the images: a key goes to a key whose
  fields are images of single generators. A key kept only through an equation of
  the target is not recognized.
- A glued state is asked to satisfy the keys of the two parts, not those of the
  glued schema: a value object of the glued schema has the fields of both parts,
  so its key is weaker, and the keys of the parts imply it (`keys_of_keysOf`).
- `Σ_T` on attributed states stays with translations without conversions; the
  example of a translation without `Σ_T` along OrdersPL → Orders is dropped since
  that arrow now converts.
- Schemas keep equations without conversions. A translation that converts is
  valid, induces a functor between the categories with conversions and
  restricts states and data; gluing, merges and open schemas stay with
  translations whose images of attributes have no conversions. Equations that
  end in conversions are a conditional item: the category with conversions takes
  them as they are, but the results on attributed states would hold only on a
  subcategory, `Σ_T` would need a new condition, and path equality with them is
  sound but not complete once two parts are glued.

Review after step 14 (2026-11-16); where it differs, it supersedes the decisions
of step 14 and of the design review:

- Normal form: a result of its own, used where an inclusion is required.
  Validity, restriction and kept keys are computed on the translation itself, so
  the design review's "csd computes with its normal form" is not what is built.
  The normal form makes a consumer an open schema with the published language as
  its input, which composes with an owner that includes the published language;
  the claim `normalForm` establishes it for a certificate. A published language
  whose translation into its owner converts is not composed this way; the
  conditional item on equations that end in conversions would allow it.
- Agreement and conformance: two states agree on a shared schema when their
  restrictions are isomorphic, and one conforms to the other when its restriction
  has a morphism into the other's. Conformance is the relation of an upstream and
  a downstream that holds part of what is published, and what a functor on the lax
  integration gives along each arrow; that reading is not proved. The design
  review's "states that agree on it are the states of the pushout" is proved for
  equal restrictions along the inclusions out of a kernel (`Gluing.stateEquiv`,
  `vstateEquiv`), not along translations in general.
- The claim `agreement` compares the two restrictions as data, so the two states
  number the entities of the shared schema alike. The claim `conformance` takes a
  homomorphism as witness and leaves the numbering free.
- Keys of states with conversions are the keys of their restriction to `S.cat`.
  The closure of item 15 is defined on attributed states.
- `keyNotKept` stays a failure on every arrow. On the arrow from a published
  language into its owner, the condition is what makes the published keys hold.
  On an arrow into a consumer it is sufficient and not necessary: in a state that
  agrees with the owner's, the keys of the published language hold whatever the
  consumer declares (`Translation.Agree.keys`).
- The claim `restriction` is read in the literal interpretation only, so it needs
  a sound list of value types and literals that fit, which the claim `state`
  already asks.
- The conditions on a map are checks on the document, not claims of its
  certificate: they concern names and arrows, and a certificate has schemas and
  states. `csd-check` lists them after the claims, and a document passes when both
  pass (`MapDoc.check`).
- A cycle is a problem of a document: the design gives a map a rank. The ranks
  are computed by as many rounds as there are contexts and then verified along
  each arrow; that a map without cycles passes is not proved.
- A published language is marked on its arrow into the owner (`publishes`). The
  format has no other way to tell it from another upstream context, and unmarked
  arrows are not checked for it.
- A declared route equation is read as two typed routes and checked by
  `checkRouteEqn`; an equation whose sides are not routes between the same
  contexts, or are both empty, is refused.
- The format is `csd-ddd/2`: translations that convert, publishing arrows and the
  claims `keysKept`, `agreement`, `conformance` and `normalForm` are new, and a
  checker of version 1 would report them as failures instead of refusing the
  document. The readers accept version 1, which version 2 extends.
- `csd-check` imports `ContextMap.lean`, with Mathlib's Grothendieck construction,
  for the check of route equations; its stripped executable stays at 172 MB.

Arrows that include their source (2026-12-14):

- The mark is on the arrow, not a list on the context: the arrow already names
  the dependency, and a second list would repeat it.
- The full schema is computed when the document is read into claims; the
  document keeps each context's own declarations, so a writer writes back what it
  read. Theorems about context map documents hold of the full schemas unchanged.
- An included context brings every declaration but its aggregates: an arrow does
  not carry aggregates, and the owner of a published language must hold its
  entity types as roots. Keys, value objects and subtypes come along, since an
  arrow must keep them.
- A context reached along two routes is included once. A name declared by two
  included contexts, or by an included context and the one that includes it, is
  declared twice and fails well-formedness, rather than being identified.
- That the empty translation into a full schema is valid is checked as a claim,
  not proved for every document.
- The format is `csd-ddd/3`: a checker of version 2 would ignore the mark and
  report the declarations its target does not list as missing, instead of
  refusing the document.

Next step 15:

- The closure is a quotient by a relation defined inductively, on any state, not
  an iteration on finite states. Consistency, the universal property and the
  reflection are proved once for all states; the computation on data is related to
  it afterwards.
- Consistent means that the keys identify no two distinct values, and it is
  equivalent to having a morphism into a state that satisfies the keys. The
  reflection is from the consistent states, which is the largest class on which
  it can exist.
- A merge is stated for pushouts of states along any shared state. On data only
  the sum is computed: with keys, the shared entities are those the keys
  identify.
- `Σ_T` with keys is the closure of `Σ_T`, a partial left adjoint: its domain is
  the states whose `Σ_T` is consistent. The adjunction needs `AttrBijective` and
  not `KeysKept`. `KeysKept` says where `Δ_T` lands: without it, `Δ_T` of a state
  that satisfies the keys is a state of the source that may break a key of the
  source. So an arrow that fails `keyNotKept` still carries data downstream with
  the closure; what it loses is that the downstream data, read back through the
  arrow, satisfies the keys of the upstream schema.
- The computation on data is verified by an invariant and by checks at run time,
  not by a proof of the algorithm: each merge is justified by a key or by a
  reference, so the classes are contained in the relation of the keys
  (`inv_reps`); that the quotient is a state that satisfies the keys and that the
  map onto it is a homomorphism is checked on the result (`closedOk`). A result
  is therefore always right, and `undetermined` is not excluded.
- The sum of two finite states is shown to be their coproduct through a criterion
  for all colimits of states, at the entity types, and a check of the sum
  (`checkSum`).
- Limits: non-empty limits keep keys. The states that satisfy the keys have no
  terminal object in general, so `isRightAdjoint_restrictStateFunctor_iff`, whose
  proof uses the terminal state, has no counterpart for them.
- The Julia side and `csd-check` do not compute the closure; it is a function and
  theorems of the library, used with `decide` in the examples.
- The import of Context Mapper models gives the entity types it adds to a
  downstream context the keys of the published language, on the published fields
  it also adds. Such an entity type stands for the published one, so it is
  identified the same way; with `keyNotKept` a failure on every arrow, an import
  without the keys does not pass.

Next step 16:

- An event type is declared over a published language and its schema is the
  published language with one more entity type, not a schema of its own with the
  roots as identities, as the aggregate schemas are. The published language is
  then included in the event schema by an inclusion that keeps names, and an
  occurrence over a state is one more entity in that state.
- "Translated with the published language" is through views: a context sees the
  published language as the restriction of its state along its translation, and
  an occurrence is checked against that view. No translation of event schemas is
  defined; that a translation of the published language extends to the event
  schemas of its source and its target is not stated.
- A consumer accepts an occurrence when its references resolve in its own view. A
  consumer that does not hold the order yet refuses an occurrence about it: the
  published state reaches a consumer by `Σ` or by agreement, not by events.
- The entity type of an event is an aggregate of its own, and a value object when
  the event type has a field, so the checks of schemas apply: an event type with
  a field named twice, or with a reference to a member of an aggregate, is not
  well formed. An event type without fields was refused until item 17
  (2026-11-17): a value object needs a field, and 30 of the 45 domain events of
  the Context Mapper examples have none.
- Occurrences are emitted by the services of `Events.lean`, as events of the
  context of the published language, which has routes to the owner and to each
  consumer. The machines of `Production` do not emit them.
- The format carries event types on the contexts of a map document, within
  `csd-ddd/2`: no document of version 2 was deployed before. An event type is
  checked over its context, published language or not.
- `keyNotKept` stays a failure on every arrow (2026-11-16).

Next step 17:

- A value object becomes a record type only when it has no reference, is not a
  root, is in no hierarchy, and its fields are single attributes of types that
  are not records: fields of records are flat. Every other value object stays an
  entity type, as in item 12.
- Records are shared by the model through the list of value types. The first
  value object of a name that qualifies gives the record; one of the same name
  and fields in another context is the same record, and one with other fields
  stays a value object of its context.
- A domain event goes where its aggregate is published: to each published
  language that publishes the root of its aggregate, otherwise to its context.
  Its references are kept when they go to a root of its context, or to an entity
  type of the published language; any other reference, a nullable reference and
  a collection are reported and left out, since the fields of an event type are
  single and its references are required.
- The fields of a domain event include those of the domain events it extends; an
  abstract domain event is not an event type. Commands stay entity types.
- An event type without fields is checked, with an entity type that is not a
  value object, rather than given an invented field by the import.

Next step 18:

- State spaces are thin: preorders of reachability, not categories of runs. Two
  runs to the same state are not told apart, so inevitability and fairness are
  not stated; item 20 adds the runs. The pullback and the comma of thin spaces have the componentwise
  order; that the glued systems reach it through glued states, step by step, is
  not proved.
- A step relation presents a space, and `GeneratedBy` checks that the order is
  its closure. No step is a function: a space says what can happen, not what a
  command computes.
- Atoms are `always p`, the largest set inside `p` closed under reachability, so
  every formula persists.
- Eventual consistency is `¬¬□` of consistency: recoverability. It holds where
  consistency can always be restored for good, not where every run restores it.
- Quantifiers bind by functions, not by variables in contexts. Types of entities
  are subobjects of constant copresheaves: an entity keeps its identity and is
  never removed.
- That the formulas and `holds` are a fragment of the internal language of the
  copresheaves on a state space and its Kripke–Joyal semantics is stated, not
  proved; item 20 proves it (`KripkeJoyal.lean`).
- Aggregates are independent: a family of them is the product of their spaces,
  and a rule across them a subspace with the order of the product.

Next step 19:

- Payments in place of Shipping: in the example map Shipping meets Orders through
  the Customers kernel and does not consume OrdersPL; Payments does, and receives
  `OrderPlaced` in `Examples/Events.lean`.
- The stages of a lifecycle and their order are declared; the data gives the
  current stage. Commands on finite states that move an entity from a stage to
  the next are not modelled.
- OrdersPL publishes no status, so it is read by presence; the publication of the
  owner's lifecycle is presence, which `present_view` shows to be restriction.
- Occurrences are abstracted by the root they name: the occurrences of
  `OrderPlaced` emitted so far are those of the published orders. That a checked
  occurrence names a present order is proved (`occurrence_present`); that every
  published order had an occurrence is the abstraction.
- A family covers the first `n` entities of the root, numbered as in finite
  states.

Next step 20:

- A run may stay at a state: every state has a run, and a state without steps is
  final, not a deadlock.
- Fairness is strong and per step: a fair step from a state that recurs is taken
  again and again. Which steps are fair is declared: in the example, the issue of
  the invoice and the timeout, not the payment. In a gluing, a fair step of a
  part is fair in every state of the system where it applies (`comma.step` of
  the fair steps); in a family, a fair step of a member is fair in every state of
  the family (`StateSpace.pi.step`).
- Inevitability is checked by `stuck`, whose soundness is proved and whose
  completeness is not; counter-examples are runs that stay at a state, or runs
  given in the example.
- Asynchrony as a delay relates two runs; the steps of the asynchronous system
  interleave the owner's and the consumer's (`comma.step`), and the delay of a
  run of the system is not constructed.
- Kripke–Joyal: truth values are Mathlib's subpresheaves of the terminal
  presheaf, which `Subpresheaf.orderIsoSubobject` identifies with its
  subobjects. Each operation is defined by its universal property and computed
  at each state. The covers of the Kripke–Joyal clauses are trivial for
  presheaves and are not formalised.
- Beth: a node of the tree is a run up to a time; its states after that time do
  not count, so two nodes that agree up to it are isomorphic in the preorder.
  Beth semantics covers the formulas over one state space (`LocalFormula`).
- Inevitability is a topology on the tree of runs, not on the state space, which
  forgets the runs: forcing at the root of a state is what relates the two
  (`beth_always_root`).

Next step 21:

- Stages are the values of an attribute of the root with a finite value type, an
  enumeration or `bool`, so the data gives the current stage, as in item 19; a
  lifecycle without an attribute is read by presence, with the one stage
  `present`. Absent is not a stage.
- The order of the stages is not declared: it is the one the steps generate. A
  stage that no step reaches from absent is a problem (`unreachedStage`).
- A step emits event types; an event type has occurred at a stage at or after a
  stage that a step emitting it enters. Occurrences are abstracted by stages, as
  in item 19.
- The stage that a published language shows of a stage of the owner or of a
  consumer is read through the image of the attribute of the published language,
  a path of conversions applied to the stage as a literal; a published language
  without a lifecycle on an entity type is read by presence. A map that is not
  monotone is a problem, not a coarser order.
- Policies on an arrow name an entity type of the published language: the
  states are those of one aggregate, the owner's root and the consumer's glued
  over it. Aggregates are independent, so the check on one aggregate is the
  check on every family (`Formula.holds_every_members`, `inevitably_pi`).
- A policy that holds a formula is checked as `□ when → φ` at every state; a
  liveness policy by `stuck` from every state where its condition holds. The
  check of liveness is sound and not complete: a failure lists the states
  `stuck` keeps, not a fair run that avoids the condition.
- A consumer that does not follow is reported with a stage and the published
  stage it cannot follow, not with a run. The fair steps of a gluing are the fair
  steps of its parts (`comma.step`, `pullback.step` of the fair steps).
- The format is `csd-ddd/4`: a checker of version 3 would pass a document without
  checking its lifecycles and policies, instead of refusing it. The Julia side
  reads version 4 and ignores the new keys; its certificate is unchanged.
- csd-editor writes steps, conditions, formulas and claims each as one line of
  text, with `→` and the words of the conditions. A model written in CML keeps
  its lifecycles in its document: Context Mapper has no form for them.

Next step 22:

- The parts of the whole map are lifecycles, not published languages: the
  published stages are the targets of the maps along the arrows, as in item 18.
  A part is a lifecycle linked to the owner's lifecycle on an entity type
  through arrows out of published languages; at most one per context, so that
  conditions name parts by context as in item 21. A second lifecycle of the same
  context is a problem, not a second part.
- The states are the families of stages that agree along every arrow, built by
  enumeration and bounded: more than 4096 families of stages is a problem. The
  space is the lax limit of `MapSpace.lean`, whose universal property is proved
  for any diagram; the checker builds it for the diagram of the document.
- A step moves one group of parts glued synchronously, connected through
  synchronous arrows; a fair step moves the group by fair steps. For one arrow
  these are the steps of item 20 (`step_comma`, `step_pullback`).
- A policy of a published language names an entity type of the language; it is
  written on the published language, the context that both sides read.
- The checks compute on a list of all the states, proved complete: the formulas
  at all states at once, and inevitability by a fixpoint computed once for all
  states, whose remaining states no state where the condition holds may reach.
  For a lifecycle or a gluing the claims and the reports are those of item 21.
  The check of liveness stays sound and not complete.
- The format is `csd-ddd/5`: a checker of version 4 would pass a document without
  checking the policies of its published languages, instead of refusing it. The
  Julia side reads version 5 and ignores the new keys.
