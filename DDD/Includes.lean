import DDD.Json

/-!
# Arrows that include their source

A context that conforms to an upstream context, or consumes a published language,
holds the declarations of that context under their names: the arrow is the
inclusion of its source, the empty translation. An arrow of a context map document
marked as including (`MapDoc.included`, `"includes": true` in the exchange format)
is such an inclusion whose image the document does not repeat: its target lists
only its own declarations, and the schema of the target is computed.

- `Schema.append`: the declarations of one schema followed by those of another.
- `Schema.included`: what a context that includes a schema holds of it, every
  declaration but the aggregates. Aggregates are boundaries of consistency of the
  context that declares them, which an arrow does not carry: the owner of a
  published language holds its entity types as roots (`Translation.RootsOnly`),
  and a consumer draws its own boundaries.
- `MapDoc.includedOf`: the contexts whose declarations a context holds besides
  its own, along the arrows into it that include and, through them, the arrows
  into their sources: each once, after the contexts it includes, so that a
  context included along two routes is counted once. A depth-first walk that
  skips the contexts it has visited computes it, so the work grows with the
  number of arrows, not of routes.
- `MapDoc.fullSchema`: the schema of a context, the declarations of the contexts
  it includes (without their aggregates), in that order, then its own.

The claims of a document are about the full schemas (`MapDoc.certificate`,
`Report.lean`): a declaration that a context repeats from one it includes is
declared twice, and fails its well-formedness, and an arrow that includes is
checked as every arrow is, as a translation that keeps keys. A document without
arrows that include has the schemas it lists (`fullSchema_of_included_nil`).
-/

namespace DDD

namespace Schema

/-- The declarations of `S` followed by those of `T`. -/
def append (S T : Schema) : Schema where
  entities := S.entities ++ T.entities
  refs := S.refs ++ T.refs
  attrs := S.attrs ++ T.attrs
  eqns := S.eqns ++ T.eqns
  aggregates := S.aggregates ++ T.aggregates
  valueObjects := S.valueObjects ++ T.valueObjects
  keys := S.keys ++ T.keys
  subtypes := S.subtypes ++ T.subtypes

/-- What a context that includes `S` holds of it: its declarations but its
aggregates. -/
def included (S : Schema) : Schema := { S with aggregates := [] }

end Schema

namespace MapDoc

variable (M : MapDoc)

/-- The declarations of the context named `n`, as the document lists them. -/
def ownSchema (n : String) : Schema :=
  ((M.contexts.lookup n).map (·.1)).getD { entities := [] }

/-- The sources of the arrows into `t` that include, in the order of the arrows. -/
def includedSources (t : String) : List String :=
  (M.arrows.filter fun a => a.2.2.1 == t && M.included.contains a.1).map (·.2.1)

/-- The walk from `t` along at most `k` arrows that include, after the contexts
`acc`: each source of an arrow into `t` that include and is not in `acc` yet,
after the contexts it includes. -/
def visit : Nat → String → List String → List String
  | 0, _, acc => acc
  | k + 1, t, acc => (M.includedSources t).foldl (fun acc s =>
      if acc.contains s then acc else
        let acc' := visit k s acc
        if acc'.contains s then acc' else acc' ++ [s]) acc

/-- The contexts whose declarations the context `t` holds besides its own, along at
most `k` arrows that include: each once, after the contexts it includes. -/
def includedOf (k : Nat) (t : String) : List String := M.visit k t []

/-- The schema of the context `n` whose own declarations are `S`: the declarations
of the contexts it includes, without their aggregates, then `S`. The search
follows at most as many arrows as the document has contexts, which reaches every
context it includes when the map has no cycle; on a cycle, which fails the
conditions on the map, the context is not counted among those it includes. -/
def fullSchema (n : String) (S : Schema) : Schema :=
  ((M.includedOf M.contexts.length n).filter (· != n)).foldr
    (fun m acc => (M.ownSchema m).included.append acc) S

theorem includedOf_of_included_nil (h : M.included = []) (k : Nat) (t : String) :
    M.includedOf k t = [] := by
  cases k <;> simp [includedOf, visit, includedSources, h]

/-- Without arrows that include, the schema of each context is the one listed. -/
theorem fullSchema_of_included_nil (h : M.included = []) (n : String) (S : Schema) :
    M.fullSchema n S = S := by
  simp [fullSchema, includedOf_of_included_nil M h]

end MapDoc

end DDD
