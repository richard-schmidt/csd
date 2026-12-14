import DDD.MapCheck

/-!
# Example: arrows that include their source

`map` has a published language `OrdersPL` (orders and their lines), its owner
`Orders` and a consumer `Payments`. Both arrows out of `OrdersPL` include it, so
neither `Orders` nor `Payments` lists the orders and lines: `Orders` lists its
customers and the reference from an order to its customer, `Payments` its
invoices and the reference from an invoice to its order. Their full schemas hold
the declarations of `OrdersPL` without its aggregate, so the lines are no member
of an aggregate of the owner, as a published language requires.

- `map` passes its claims and the conditions on the map (`map_check`, in the
  kernel), so it is a context map on its full schemas (`documentMap`); the report
  of `csd-check` has no failure.
- `diamond`: a kernel included by two contexts that a third includes is counted
  once. `ladder`: twenty layers of two contexts, each including both contexts of
  the layer before, have 2^19 routes from the last layer to the first; each
  context is visited once.
- `translating`: an arrow that includes and lists an image fails the condition
  `checkIncludes`, with the problem `includeTranslation`.
- `repeating`: a context that lists a declaration of a context it includes
  declares it twice, and fails its well-formedness.
- The map goes through JSON text and back, and reads from a document of
  `csd-ddd/3` written by hand.
-/

set_option linter.hashCommand false

namespace DDD.Examples.Includes

open Lean

/-- Orders with their lines, as Orders publishes them. -/
def ordersPL : Schema where
  entities := ["Order", "Line"]
  refs := [⟨"order", "Line", "Order"⟩]
  attrs := [⟨"total", "Order", .decimal⟩, ⟨"quantity", "Line", .int⟩]
  aggregates := [⟨"Order", [⟨"Line", "order"⟩]⟩]

/-- What Orders lists: its customers, and who placed each order. -/
def ordersOwn : Schema where
  entities := ["Customer"]
  refs := [⟨"customer", "Order", "Customer"⟩]
  attrs := [⟨"name", "Customer", .string⟩]
  aggregates := [⟨"Customer", []⟩]

/-- What Payments lists: its invoices, each for an order. -/
def paymentsOwn : Schema where
  entities := ["Invoice"]
  refs := [⟨"order", "Invoice", "Order"⟩]
  attrs := [⟨"amount", "Invoice", .decimal⟩]
  aggregates := [⟨"Invoice", []⟩]

/-- The map: the published language included by its owner and by a consumer. -/
def map : MapDoc where
  contexts := [("OrdersPL", ordersPL, false), ("Orders", ordersOwn, false),
    ("Payments", paymentsOwn, false)]
  arrows := [("ordersPL_orders", "OrdersPL", "Orders", {}),
    ("ordersPL_payments", "OrdersPL", "Payments", {})]
  published := ["ordersPL_orders"]
  included := ["ordersPL_orders", "ordersPL_payments"]

/-- The full schema of `Orders`: the declarations of `OrdersPL` without its
aggregate, then its own. -/
theorem orders_full : map.fullSchema "Orders" ordersOwn =
    { entities := ["Order", "Line", "Customer"]
      refs := [⟨"order", "Line", "Order"⟩, ⟨"customer", "Order", "Customer"⟩]
      attrs := [⟨"total", "Order", .decimal⟩, ⟨"quantity", "Line", .int⟩,
        ⟨"name", "Customer", .string⟩]
      aggregates := [⟨"Customer", []⟩] } := by
  decide +kernel

/-- The map passes its claims and the conditions on the map. -/
theorem map_check : map.check = true := by decide +kernel

#guard map.conditions.all (·.2.1)
#guard map.report.getObjValD "failed" == (0 : Nat)

/-- The map as a context map on the full schemas of its contexts. -/
def documentMap : ContextMap map.Ctx := MapDoc.contextMap map_check

/-! ## Routes -/

/-- A kernel `K` included by `A` and `B`, both included by `C`. -/
def diamond : MapDoc where
  contexts := [("K", { entities := ["Customer"] }, true), ("A", { entities := ["Order"] }, false),
    ("B", { entities := ["Parcel"] }, false), ("C", { entities := ["Report"] }, false)]
  arrows := [("k_a", "K", "A", {}), ("k_b", "K", "B", {}), ("a_c", "A", "C", {}),
    ("b_c", "B", "C", {})]
  included := ["k_a", "k_b", "a_c", "b_c"]

#guard diamond.includedOf diamond.contexts.length "C" == ["K", "A", "B"]
#guard (diamond.fullSchema "C" (diamond.ownSchema "C")).entities ==
  ["Customer", "Order", "Parcel", "Report"]
#guard diamond.report.getObjValD "failed" == (0 : Nat)

/-- Twenty layers of two contexts, `C0` and `C1` first; each context includes both
contexts of the layer before. -/
def ladder : MapDoc where
  contexts := (List.range 40).map fun i => (s!"C{i}", { entities := [s!"E{i}"] }, false)
  arrows := (List.range 38).flatMap fun i =>
    let j := i - i % 2 + 2
    [(s!"a{i}", s!"C{i}", s!"C{j}", {}), (s!"b{i}", s!"C{i}", s!"C{j + 1}", {})]
  included := (List.range 38).flatMap fun i => [s!"a{i}", s!"b{i}"]

#guard (ladder.includedOf ladder.contexts.length "C39").length == 38
#guard (ladder.fullSchema "C39" (ladder.ownSchema "C39")).entities.length == 39
#guard ladder.report.getObjValD "failed" == (0 : Nat)

/-! ## Failures -/

/-- The arrow into Payments includes and renames. -/
def translating : MapDoc :=
  { map with arrows := [("ordersPL_orders", "OrdersPL", "Orders", {}),
      ("ordersPL_payments", "OrdersPL", "Payments", { entities := [("Order", "Order")] })] }

#guard !translating.checkIncludes
#guard (translating.arrows.flatMap translating.includeProblems).map
    (·.getObjValD "kind") == [.str "includeTranslation"]

/-- Payments lists the orders it includes. -/
def repeating : MapDoc :=
  { map with contexts := [("OrdersPL", ordersPL, false), ("Orders", ordersOwn, false),
      ("Payments", { paymentsOwn with entities := ["Order", "Invoice"] }, false)] }

#guard !repeating.certificate.checkClaim (.wellFormed "Payments")
#guard repeating.report.getObjValD "failed" == (2 : Nat)

/-! ## The exchange format -/

-- Encoding, printing, parsing and decoding gives back the map.
#guard match Json.parse (map.toJson).compress >>= MapDoc.ofJson with
  | .ok m => decide (m = map)
  | .error _ => false

/-- `map` written by hand: the arrows that include are marked, `publishes` and
`includes` absent are false. -/
def written : String :=
  "{\"format\": \"csd-ddd/3\", \"kind\": \"map\", \"contexts\": [" ++
  "{\"name\": \"OrdersPL\", \"schema\": {\"entities\": [\"Order\", \"Line\"]," ++
  " \"references\": [{\"name\": \"Line.order\", \"target\": \"Order\"}]," ++
  " \"attributes\": [{\"name\": \"Order.total\", \"type\": \"decimal\"}," ++
  " {\"name\": \"Line.quantity\", \"type\": \"int\"}]," ++
  " \"aggregates\": [{\"root\": \"Order\", \"members\": [{\"entity\": \"Line\"," ++
  " \"owner\": \"order\"}]}]}}," ++
  " {\"name\": \"Orders\", \"schema\": {\"entities\": [\"Customer\"]," ++
  " \"references\": [{\"name\": \"Order.customer\", \"target\": \"Customer\"}]," ++
  " \"attributes\": [{\"name\": \"Customer.name\", \"type\": \"string\"}]," ++
  " \"aggregates\": [{\"root\": \"Customer\", \"members\": []}]}}," ++
  " {\"name\": \"Payments\", \"schema\": {\"entities\": [\"Invoice\"]," ++
  " \"references\": [{\"name\": \"Invoice.order\", \"target\": \"Order\"}]," ++
  " \"attributes\": [{\"name\": \"Invoice.amount\", \"type\": \"decimal\"}]," ++
  " \"aggregates\": [{\"root\": \"Invoice\", \"members\": []}]}}]," ++
  " \"arrows\": [{\"name\": \"ordersPL_orders\", \"source\": \"OrdersPL\"," ++
  " \"target\": \"Orders\", \"publishes\": true, \"includes\": true," ++
  " \"translation\": {\"entities\": [], \"generators\": []}}," ++
  " {\"name\": \"ordersPL_payments\", \"source\": \"OrdersPL\", \"target\": \"Payments\"," ++
  " \"includes\": true, \"translation\": {\"entities\": [], \"generators\": []}}]}"

#guard match Json.parse written >>= MapDoc.ofJson with
  | .ok m => decide (m = map)
  | .error _ => false

end DDD.Examples.Includes
