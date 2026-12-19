import DDD.Json
import DDD.MapCheck
import DDD.Examples.Integration
import DDD.Examples.Gluing
import DDD.Examples.Structure
import DDD.Examples.Conversions

/-!
# Example: the context map in the exchange format

`workspace` is the document that the Julia side reads: the context map of
`Integration.lean` as a `MapDoc`, the expected results of the strict
non-interference check for the Customers kernel (both legs full and faithful,
`Gluing.orders_fullyFaithful` and `Gluing.shipping_fullyFaithful`), and the
failing kernel of `Gluing.lean` as a scenario (the leg from Orders fails the
check, `Gluing.delivery_check`), and a scenario whose two sides share a name
outside the kernel (`created_clash`), which the Julia side qualifies with the
context names before gluing. `cli/CsdExport.lean` writes it to
`julia/data/workspace.json`.

The map declares the value types its schemas use (`mapTypes`); in the workspace
it declares the list `Conversions.types` with its tables and record (`valueTypes`),
which the conversions and the samples use. The workspace also carries three
samples: the
schema `deliveries` with a value type of each kind and a finite state whose
literals are written in other forms than their normal forms, the schema `sales`
of `Structure.lean` with value objects, keys and a subtype, and a state that
satisfies its keys, and the schema `billing` of `Conversions.lean` with a record
value. The Julia side passes them through to its certificate, whose reader puts
the literals in normal form and checks the keys.

`publishCertificate` claims the restriction of a state of Orders along
OrdersPL → Orders, whose translation sends the date an order was placed to the
date of its instant (`Integration.ordersPublish`); Lean computes it with
`FinState.vrestrictLit`, and the date is that of the instant in UTC.

`agreementCertificate` relates a state of Orders and states of Payments on the
published language: with an invoice for the order the two agree (claim
`agreement`), before the invoice Payments conforms to Orders without agreeing
(claim `conformance`), and an invoice dated in another time zone does neither.

The map publishes the event type `OrderPlaced` with the published language of
Orders (`orderPlaced`); `Examples/Events.lean` has its occurrences.

The map declares the lifecycle of an order of Orders, read from its status, with
the timeout as a fair step (`orderLifecycle`), and the invoices of Payments by
presence, their issue a fair step (`invoiceLifecycle`): the lifecycles and fair
steps of `OrderLifecycle.lean` and `Liveness.lean`. Payments glues with Orders on
their published language asynchronously, with the policies of those modules
(`ordersPaymentsPolicies`). Every claim about behaviour holds
(`map_behaviour`).

`map` passes its claims and the conditions on the map (`map_check`, in the
kernel), so it is a context map on its contexts (`documentMap`), and each context
embeds into its lax integration (`document_nonInterference`).

`exampleMap`, the example map as `cli/CsdExport.lean` writes it to
`cli/test/example-map.json`, is `map` with its notes: a description of each context,
entity type, event type, value type and arrow and of some fields, and the name of
each step with who takes it (`place` by the customer, `cancel` by a timeout). The
readers ignore the notes, so it reads as `map`.

`conversions` lists paths of conversions and literals in normal form; the Julia
side applies the conversions and claims the results, which Lean checks with
`TypeList.applyLit`. `pathEqualities` lists equal paths of `billing`; the Julia
side passes them on as claims, and Lean checks them with `Schema.pathEqV`.

The round trips through JSON text are tested with `#guard`: schemas,
translations, the map, and finite states of the Customers kernel and of the
sample. The readers ignore descriptions: `describedMap`, a map document with a
description on each element that can carry one, reads as the same map as
`plainMap`, the same document without them.
-/

set_option linter.hashCommand false

namespace DDD.Examples.Exchange

open Lean Integration

/-- The name of each context. -/
def contextName : Context → String
  | .Catalog => "Catalog"
  | .CatalogPL => "CatalogPL"
  | .Orders => "Orders"
  | .OrdersPL => "OrdersPL"
  | .Customers => "Customers"
  | .Payments => "Payments"
  | .Shipping => "Shipping"

/-- The contexts, upstream first. -/
def contexts : List Context :=
  [.CatalogPL, .OrdersPL, .Customers, .Catalog, .Orders, .Payments, .Shipping]

/-- The arrows, with their names. -/
def arrows : List (String × String × String × Translation) :=
  [("catalogPL_catalog", "CatalogPL", "Catalog", translation Arrow.catalogPL_catalog),
   ("catalogPL_orders", "CatalogPL", "Orders", translation Arrow.catalogPL_orders),
   ("ordersPL_orders", "OrdersPL", "Orders", translation Arrow.ordersPL_orders),
   ("ordersPL_payments", "OrdersPL", "Payments", translation Arrow.ordersPL_payments),
   ("customers_orders", "Customers", "Orders", translation Arrow.customers_orders),
   ("customers_shipping", "Customers", "Shipping", translation Arrow.customers_shipping)]

/-- The value types of the workspace and of the samples. -/
def valueTypes : TypeList := Conversions.types

/-- The value types of the example map: those its schemas use, the first four of
`valueTypes`, without its tables and record. -/
def mapTypes : TypeList where
  decls := [("OrderStatus", .enum ["placed", "paid", "shipped", "cancelled"]),
    ("PaymentMethod", .enum ["card", "invoice", "transfer"]),
    ("DeliveryStatus", .enum ["scheduled", "dispatched", "delivered"]),
    ("Money", .over .decimal)]

#guard mapTypes.decls == valueTypes.decls.take 4

/-- The event type of a placed order, over the published language of Orders: the
order, its customer, and the instant. -/
def orderPlaced : EventType where
  name := "OrderPlaced"
  refs := [("order", "Order"), ("customer", "Customer")]
  attrs := [("at", .timestamp)]

/-- The lifecycle of an order (`OrderLifecycle.lean`), read from its status: an
order is placed when it is created, which emits `OrderPlaced`, then paid and
shipped, or cancelled before payment. The cancellation of an order left unpaid
is a timeout, a fair step (`Liveness.lean`). Every placed order is inevitably
paid, shipped or cancelled. -/
def orderLifecycle : LifecycleDecl where
  root := "Order"
  attr := some "status"
  steps := [{ source := none, target := "placed", emits := ["OrderPlaced"] },
    { source := some "placed", target := "paid" }, { source := some "paid", target := "shipped" },
    { source := some "placed", target := "cancelled", fair := true }]
  policies := [{ name := "settled", when := .occurred "OrderPlaced",
                 claim := .inevitably (.stage "Orders" ["paid", "shipped", "cancelled"]) }]

/-- The invoices of Payments, by presence. The issue of an invoice is the delivery
of `OrderPlaced`, which the infrastructure guarantees: a fair step. -/
def invoiceLifecycle : LifecycleDecl where
  root := "Invoice"
  steps := [{ source := none, target := "present", fair := true }]

/-- The policies of the arrow from the published language of Orders into Payments,
for each order: the policy of `OrderLifecycle.lean`, that once `OrderPlaced` has
occurred an invoice remains reachable; and those of `Liveness.lean`, that the
invoice of a placed order is inevitably issued, that the view of Payments
inevitably catches up with the publication, and that a placed order is
inevitably settled and invoiced. -/
def ordersPaymentsPolicies : List Policy :=
  [{ name := "invoiceReachable", when := .occurred "OrderPlaced",
     claim := .holds (.not (.not (.always (.present "Payments")))) },
   { name := "invoiced", when := .occurred "OrderPlaced",
     claim := .inevitably (.present "Payments") },
   { name := "consistent", claim := .inevitably .consistent },
   { name := "done", when := .occurred "OrderPlaced",
     claim := .inevitably (.and (.stage "Orders" ["paid", "shipped", "cancelled"])
       (.present "Payments")) }]

/-- The context map as data. The arrows from the two published languages into
their owners are marked as publishing, and the published language of Orders
publishes the event type `OrderPlaced`. Orders and Payments declare the
lifecycles of an order and of an invoice, and Payments glues with Orders on their
published language asynchronously, with the policies `ordersPaymentsPolicies`
on the order. -/
def map : MapDoc where
  valueTypes := mapTypes
  contexts := contexts.map fun c => (contextName c, schema c, kernel c)
  arrows := arrows
  published := ["catalogPL_catalog", "ordersPL_orders"]
  events := [("OrdersPL", orderPlaced)]
  lifecycles := [("Orders", orderLifecycle), ("Payments", invoiceLifecycle)]
  asynchronous := ["ordersPL_payments"]
  policies := ordersPaymentsPolicies.map fun p => ("ordersPL_payments", "Order", p)

/-- Orders, with the date each customer was created. -/
def ordersCreated : Schema :=
  { Orders.schema with attrs := Orders.schema.attrs ++ [⟨"createdAt", "Customer", .date⟩] }

/-- Shipping, with the date each customer was created. -/
def shippingCreated : Schema :=
  { Shipping.schema with attrs := Shipping.schema.attrs ++ [⟨"createdAt", "Customer", .date⟩] }

/-- The two share `Customer.createdAt` outside the kernel, so they cannot be glued
as they are. -/
theorem created_clash : Schema.gluingClashes customers ordersCreated shippingCreated =
    ["Customer.createdAt"] := by
  decide

/-- Deliveries, with a value type of each kind. -/
def deliveries : Schema where
  entities := ["Delivery"]
  attrs := [⟨"id", "Delivery", .uuid⟩, ⟨"status", "Delivery", .named "DeliveryStatus"⟩,
    ⟨"scheduledFor", "Delivery", .datetime⟩,
    ⟨"dispatchedAt", "Delivery", .optional .timestamp⟩,
    ⟨"window", "Delivery", .duration⟩, ⟨"opensAt", "Delivery", .time⟩,
    ⟨"fee", "Delivery", .named "Money"⟩, ⟨"note", "Delivery", .optional .string⟩]

/-- A column of literals of one value type. -/
def col (v : ValueType) (ls : List Lit) : List (Σ _ : ValueType, Lit) := ls.map fun l => ⟨v, l⟩

/-- Two deliveries, with literals written in other forms than their normal forms. -/
def deliveriesState : FinState LitK where
  sizes := [("Delivery", 2)]
  refs := []
  attrs := [
    (("Delivery", "id"), col .uuid
      [.text "7C9E6679-7425-40DE-944B-E07FC1F90AE7", .text "9b2f0c431d2e4f5a8b6c3d4e5f6a7b8c"]),
    (("Delivery", "status"), col (.named "DeliveryStatus") [.text "dispatched", .text "scheduled"]),
    (("Delivery", "scheduledFor"), col .datetime
      [.text "2026-11-04 09:30", .text "2026-11-05T14:00:00"]),
    (("Delivery", "dispatchedAt"), col (.optional .timestamp)
      [.text "2026-11-04T09:10:00+01:00", .null]),
    (("Delivery", "window"), col .duration [.text "PT90M", .text "PT2H"]),
    (("Delivery", "opensAt"), col .time [.text "08:00", .text "08:00:00"]),
    (("Delivery", "fee"), col (.named "Money") [.text "12.50", .int 9]),
    (("Delivery", "note"), col (.optional .string) [.null, .text "Leave at the door"])]

/-- The document for the Julia side. -/
def workspace : Json := Json.mkObj [
  ("format", .str formatVersion), ("kind", .str "workspace"),
  ("map", ({ map with valueTypes := valueTypes } : MapDoc).toJson),
  ("expectations", Json.arr #[Json.mkObj [("kernel", .str "Customers"),
    ("fullyFaithful", toJson [true, true])]]),
  ("scenarios", Json.arr #[Json.mkObj [("name", .str "deliveryAddress"),
    ("kernel", Gluing.kernel₂.toJson), ("left", Gluing.orders₂.toJson),
    ("right", Gluing.shipping₂.toJson), ("fullyFaithful", toJson [false, true])],
    Json.mkObj [("name", .str "createdAt"), ("kernel", customers.toJson),
    ("left", ordersCreated.toJson), ("right", shippingCreated.toJson),
    ("qualify", toJson ["Orders", "Shipping"])]]),
  ("samples", Json.arr #[Json.mkObj [("name", .str "Deliveries"),
    ("schema", deliveries.toJson), ("state", deliveriesState.toJson)],
    Json.mkObj [("name", .str "Sales"), ("schema", Structure.sales.toJson),
    ("state", Structure.state.toJson)],
    Json.mkObj [("name", .str "Billing"), ("schema", Conversions.billing.toJson),
    ("state", Conversions.state.toJson)]]),
  ("conversions", Json.arr (Conversions.conversions.map fun (v, l, x, _) =>
    Json.mkObj [("type", Lean.toJson v), ("path", Lean.toJson l),
      ("value", Lean.toJson x)]).toArray),
  ("pathEqualities", Json.arr (Conversions.pathEqualities.map fun (l, r) =>
    Json.mkObj [("schema", .str "Billing"), ("from", Json.mkObj [("entity", .str "Invoice")]),
      ("lhs", Lean.toJson l), ("rhs", Lean.toJson r)]).toArray)]

/-! ## Round trips -/

/-- Encoding, printing, parsing and decoding gives back the value. -/
def roundTrip {α : Type} [DecidableEq α] (enc : α → Json) (dec : Json → Except String α)
    (x : α) : Bool :=
  match Json.parse (enc x).compress >>= dec with
  | .ok y => decide (y = x)
  | .error _ => false

#guard contexts.all fun c => roundTrip Schema.toJson Schema.fromJson (schema c)
#guard arrows.all fun a => roundTrip Translation.toJson Translation.fromJson a.2.2.2
#guard roundTrip MapDoc.toJson MapDoc.fromJson map
#guard roundTrip EventType.toJson EventType.fromJson orderPlaced
#guard roundTrip Schema.toJson Schema.fromJson Gluing.shipping₂

/-! ## Descriptions

A description is an optional `doc`, a string, on a context, an arrow, an event type,
an entry of the list of value types, a reference, an attribute and a field of a
record; the descriptions of the entity types of a schema are its `entityDocs`, from
the name of an entity type to its description. The readers ignore them, as they
ignore every key the format does not list. -/

/-- A map document with a description on each element that can carry one. -/
def describedMap : String :=
  "{\"format\": \"csd-ddd/2\", \"kind\": \"map\"," ++
  " \"valueTypes\": [{\"name\": \"OrderStatus\", \"values\": [\"placed\", \"paid\"]," ++
  " \"doc\": \"Where an order stands.\"}, {\"name\": \"Money\", \"base\": \"decimal\"," ++
  " \"doc\": \"An amount in francs.\"}, {\"name\": \"Address\"," ++
  " \"fields\": [{\"name\": \"street\", \"type\": \"string\"," ++
  " \"doc\": \"Street and number.\"}], \"doc\": \"Where a parcel goes.\"}," ++
  " {\"name\": \"isOpen\", \"from\": {\"named\": \"OrderStatus\"}, \"to\": \"bool\"," ++
  " \"rows\": [[\"placed\", \"true\"], [\"paid\", \"false\"]]," ++
  " \"doc\": \"Whether an order can change.\"}], \"contexts\": [{\"name\": \"Orders\"," ++
  " \"kernel\": false, \"doc\": \"Orders and who placed them.\"," ++
  " \"schema\": {\"entities\": [\"Order\", \"Customer\"]," ++
  " \"entityDocs\": {\"Order\": \"An order placed by a customer.\"," ++
  " \"Customer\": \"Who places orders.\"}, \"references\": [{\"name\": \"Order.customer\"," ++
  " \"target\": \"Customer\", \"doc\": \"Who placed it.\"}]," ++
  " \"attributes\": [{\"name\": \"Order.total\", \"type\": {\"named\": \"Money\"}," ++
  " \"doc\": \"What it costs.\"}, {\"name\": \"Order.status\"," ++
  " \"type\": {\"named\": \"OrderStatus\"}}], \"equations\": []," ++
  " \"aggregates\": [{\"root\": \"Order\", \"members\": []}, {\"root\": \"Customer\"," ++
  " \"members\": []}], \"valueObjects\": [], \"keys\": [], \"subtypes\": []}}," ++
  " {\"name\": \"OrdersPL\", \"kernel\": false, \"doc\": \"What Orders publishes.\"," ++
  " \"schema\": {\"entities\": [\"Order\"], \"entityDocs\": {\"Order\": \"An order," ++
  " as published.\"}, \"references\": [], \"attributes\": [{\"name\": \"Order.total\"," ++
  " \"type\": \"decimal\", \"doc\": \"What it costs.\"}], \"equations\": []," ++
  " \"aggregates\": [{\"root\": \"Order\", \"members\": []}], \"valueObjects\": []," ++
  " \"keys\": [], \"subtypes\": []}, \"events\": [{\"name\": \"OrderPlaced\"," ++
  " \"doc\": \"An order was placed.\", \"references\": [{\"name\": \"order\"," ++
  " \"target\": \"Order\", \"doc\": \"The order placed.\"}]," ++
  " \"attributes\": [{\"name\": \"at\", \"type\": \"timestamp\", \"doc\": \"When.\"}]}]}]," ++
  " \"arrows\": [{\"name\": \"publish\", \"source\": \"OrdersPL\", \"target\": \"Orders\"," ++
  " \"publishes\": true, \"doc\": \"Orders publishes its orders.\"," ++
  " \"translation\": {\"entities\": [{\"source\": \"Order\", \"target\": \"Order\"}]," ++
  " \"generators\": [{\"name\": \"Order.total\", \"path\": [\"total\", \"decimal\"]}]}}]," ++
  " \"routeEquations\": []}"

/-- `describedMap` without its descriptions. -/
def plainMap : String :=
  "{\"format\": \"csd-ddd/2\", \"kind\": \"map\"," ++
  " \"valueTypes\": [{\"name\": \"OrderStatus\", \"values\": [\"placed\", \"paid\"]}," ++
  " {\"name\": \"Money\", \"base\": \"decimal\"}, {\"name\": \"Address\"," ++
  " \"fields\": [{\"name\": \"street\", \"type\": \"string\"}]}, {\"name\": \"isOpen\"," ++
  " \"from\": {\"named\": \"OrderStatus\"}, \"to\": \"bool\", \"rows\": [[\"placed\"," ++
  " \"true\"], [\"paid\", \"false\"]]}], \"contexts\": [{\"name\": \"Orders\"," ++
  " \"kernel\": false, \"schema\": {\"entities\": [\"Order\", \"Customer\"]," ++
  " \"references\": [{\"name\": \"Order.customer\", \"target\": \"Customer\"}]," ++
  " \"attributes\": [{\"name\": \"Order.total\", \"type\": {\"named\": \"Money\"}}," ++
  " {\"name\": \"Order.status\", \"type\": {\"named\": \"OrderStatus\"}}]," ++
  " \"equations\": [], \"aggregates\": [{\"root\": \"Order\", \"members\": []}," ++
  " {\"root\": \"Customer\", \"members\": []}], \"valueObjects\": [], \"keys\": []," ++
  " \"subtypes\": []}}, {\"name\": \"OrdersPL\", \"kernel\": false," ++
  " \"schema\": {\"entities\": [\"Order\"], \"references\": []," ++
  " \"attributes\": [{\"name\": \"Order.total\", \"type\": \"decimal\"}]," ++
  " \"equations\": [], \"aggregates\": [{\"root\": \"Order\", \"members\": []}]," ++
  " \"valueObjects\": [], \"keys\": [], \"subtypes\": []}," ++
  " \"events\": [{\"name\": \"OrderPlaced\", \"references\": [{\"name\": \"order\"," ++
  " \"target\": \"Order\"}], \"attributes\": [{\"name\": \"at\"," ++
  " \"type\": \"timestamp\"}]}]}], \"arrows\": [{\"name\": \"publish\"," ++
  " \"source\": \"OrdersPL\", \"target\": \"Orders\", \"publishes\": true," ++
  " \"translation\": {\"entities\": [{\"source\": \"Order\", \"target\": \"Order\"}]," ++
  " \"generators\": [{\"name\": \"Order.total\", \"path\": [\"total\", \"decimal\"]}]}}]," ++
  " \"routeEquations\": []}"

#guard match Json.parse describedMap >>= MapDoc.fromJson,
    Json.parse plainMap >>= MapDoc.fromJson with
  | .ok a, .ok b => decide (a = b) && a.contexts.length == 2 && a.events.length == 1 &&
      a.published == ["publish"] && a.valueTypes.tables.length == 1
  | _, _ => false

/-! ## The example map with its notes

The notes of a map document are what its readers ignore: the descriptions, and on a
step of a lifecycle its `name`, a verb, and `by`, who takes the step. `annotate`
writes them into the document; `exampleMap`, the document that `csd-export` writes
for the example map, is `map` with the notes `exampleNotes`, and reads as `map`. -/

/-- Notes of a map document, by the names of the elements they go to. -/
structure Notes where
  /-- Descriptions of contexts. -/
  contexts : List (String × String) := []
  /-- Descriptions of entity types, by context and entity type. -/
  entities : List ((String × String) × String) := []
  /-- Descriptions of references and attributes, by context and `Entity.field`. -/
  fields : List ((String × String) × String) := []
  /-- Descriptions of arrows. -/
  arrows : List (String × String) := []
  /-- Descriptions of event types, by context and event type. -/
  events : List ((String × String) × String) := []
  /-- Descriptions of the fields of event types, by context, event type and field. -/
  eventFields : List ((String × String × String) × String) := []
  /-- Descriptions of the entries of the list of value types. -/
  valueTypes : List (String × String) := []
  /-- The name of a step and who takes it, by context, root, source stage (`none`
  from absent) and target stage. -/
  steps : List ((String × String × Option String × String) × (String × String)) := []

/-- The string at `k` of an object, empty when it has none. -/
private def strAt (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""

/-- `j` with the description `d`, when there is one. -/
private def withDoc (d : Option String) (j : Json) : Json :=
  match d with
  | some s => j.setObjVal! "doc" (.str s)
  | none => j

/-- `j` with `f` applied to each element of its array at `k`. -/
private def mapAt (k : String) (f : Json → Json) (j : Json) : Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => j.setObjVal! k (.arr (a.map f))
  | _ => j

/-- A context of a map document with its notes. -/
def Notes.context (n : Notes) (c : Json) : Json :=
  let name := strAt c "name"
  let field (f : Json) := withDoc (n.fields.lookup (name, strAt f "name")) f
  let docs := n.entities.filterMap fun ((ctx, e), d) =>
    if ctx == name then some (e, Json.str d) else none
  let schema := (c.getObjVal? "schema").toOption.getD (Json.mkObj [])
  let schema := mapAt "attributes" field (mapAt "references" field schema)
  let schema := if docs.isEmpty then schema else schema.setObjVal! "entityDocs" (Json.mkObj docs)
  let event (ev : Json) :=
    let e := strAt ev "name"
    let field (f : Json) := withDoc (n.eventFields.lookup (name, e, strAt f "name")) f
    withDoc (n.events.lookup (name, e)) (mapAt "attributes" field (mapAt "references" field ev))
  let lifecycle (lc : Json) :=
    let root := strAt lc "root"
    lc |> mapAt "steps" fun st =>
      let source := (st.getObjValAs? String "from").toOption
      match n.steps.lookup (name, root, source, strAt st "to") with
      | some (verb, who) => (st.setObjVal! "name" (.str verb)).setObjVal! "by" (.str who)
      | none => st
  withDoc (n.contexts.lookup name) (c.setObjVal! "schema" schema)
    |> mapAt "events" event |> mapAt "lifecycles" lifecycle

/-- A map document with the notes `n`. -/
def Notes.annotate (n : Notes) (j : Json) : Json :=
  j |> mapAt "contexts" n.context
    |> mapAt "arrows" (fun a => withDoc (n.arrows.lookup (strAt a "name")) a)
    |> mapAt "valueTypes" (fun d => withDoc (n.valueTypes.lookup (strAt d "name")) d)

/-- The notes of the example map: a description of each context, entity type, event
type, value type and arrow, and of the fields whose names do not say it all; the
name of each step of the lifecycles and who takes it. -/
def exampleNotes : Notes where
  contexts := [
    ("CatalogPL", "What Catalog publishes: the products on sale and the variants that can be " ++
      "ordered."),
    ("OrdersPL", "What Orders publishes: placed orders, who placed them, and the event of a " ++
      "placed order."),
    ("Customers", "The customers of the shop and their addresses, shared by Orders and Shipping."),
    ("Catalog", "The products on sale, their categories, variants and pictures."),
    ("Orders", "The orders of customers, their lines, and how far each has gone: placed, paid, " ++
      "shipped or cancelled."),
    ("Payments", "The invoices of placed orders, the payments made against them, and refunds."),
    ("Shipping", "The shipments of ordered items to customers, and the carriers that deliver " ++
      "them.")]
  entities := [
    (("CatalogPL", "Product"), "Something the shop sells."),
    (("CatalogPL", "Variant"), "A version of a product that can be ordered, with its price."),
    (("OrdersPL", "Customer"), "Someone who places orders."),
    (("OrdersPL", "Address"), "A postal address."),
    (("OrdersPL", "Order"), "A request of a customer for products, once placed."),
    (("Customers", "Customer"), "Someone who buys from the shop."),
    (("Customers", "Address"), "A postal address."),
    (("Catalog", "Category"), "A group of products, possibly within a larger group."),
    (("Catalog", "Product"), "Something the shop sells."),
    (("Catalog", "Variant"), "A version of a product that can be ordered: a size, a colour."),
    (("Catalog", "Image"), "A picture of a product."),
    (("Orders", "Customer"), "Someone who places orders."),
    (("Orders", "Address"), "A postal address."),
    (("Orders", "Order"), "A request of a customer for products, from its placement to its " ++
      "shipping or cancellation."),
    (("Orders", "OrderLine"), "One product of an order, with its quantity and price."),
    (("Orders", "Product"), "What a line orders: a variant of the catalog."),
    (("Payments", "Payer"), "The customer who pays an invoice."),
    (("Payments", "Address"), "A postal address."),
    (("Payments", "Invoice"), "What a payer owes for an order."),
    (("Payments", "InvoiceLine"), "One line of an invoice."),
    (("Payments", "Payment"), "Money received against an invoice."),
    (("Payments", "Refund"), "Money paid back on a payment."),
    (("Shipping", "Customer"), "Someone who receives shipments."),
    (("Shipping", "Address"), "A postal address."),
    (("Shipping", "Shipment"), "A parcel sent to a customer for an order."),
    (("Shipping", "Item"), "One product in a shipment."),
    (("Shipping", "Carrier"), "A company that delivers shipments.")]
  fields := [
    (("CatalogPL", "Variant.sku"), "The stock-keeping unit."),
    (("Catalog", "Category.parent"), "The larger group it belongs to."),
    (("Catalog", "Variant.sku"), "The stock-keeping unit."),
    (("Catalog", "Image.primary"), "Whether it is the main picture of its product."),
    (("OrdersPL", "Order.billTo"), "Where the invoice goes: the address of the customer."),
    (("OrdersPL", "Order.shipTo"), "Where the parcel goes."),
    (("OrdersPL", "Order.placedOn"), "The day it was placed."),
    (("Orders", "Order.billTo"), "Where the invoice goes: the address of the customer."),
    (("Orders", "Order.shipTo"), "Where the parcel goes."),
    (("Orders", "Order.placedAt"), "When it was placed."),
    (("Orders", "Order.status"), "How far it has gone."),
    (("Orders", "OrderLine.unitPrice"), "The price of one unit when the order was placed."),
    (("Orders", "Product.listPrice"), "The price in the catalog."),
    (("Payments", "Invoice.orderId"), "The order it bills."),
    (("Payments", "Payment.method"), "How it was paid."),
    (("Shipping", "Shipment.trackingCode"), "The number by which the carrier tracks it."),
    (("Shipping", "Shipment.signatureRequired"), "Whether the customer signs on delivery."),
    (("Shipping", "Item.declaredValue"), "The value declared to customs and insurers.")]
  arrows := [
    ("catalogPL_catalog", "Catalog publishes its products and their variants."),
    ("catalogPL_orders", "Orders reads the catalog: what it calls a product is a variant of the " ++
      "catalog, priced at its list price."),
    ("ordersPL_orders", "Orders publishes its placed orders; the day of placement is the date " ++
      "of the instant it was placed."),
    ("ordersPL_payments", "Payments bills placed orders: an order is an invoice, its customer " ++
      "the payer. Payments follows Orders asynchronously."),
    ("customers_orders", "Orders uses the customers of the shared kernel."),
    ("customers_shipping", "Shipping uses the customers of the shared kernel.")]
  events := [(("OrdersPL", "OrderPlaced"), "A customer placed an order.")]
  eventFields := [(("OrdersPL", "OrderPlaced", "order"), "The order placed."),
    (("OrdersPL", "OrderPlaced", "customer"), "Who placed it."),
    (("OrdersPL", "OrderPlaced", "at"), "When.")]
  valueTypes := [("OrderStatus", "How far an order has gone."),
    ("PaymentMethod", "How a payment is made."),
    ("DeliveryStatus", "How far a delivery has gone."),
    ("Money", "An amount of money.")]
  steps := [
    (("Orders", "Order", none, "placed"), ("place", "Customer")),
    (("Orders", "Order", some "placed", "paid"), ("pay", "Customer")),
    (("Orders", "Order", some "paid", "shipped"), ("ship", "Warehouse")),
    (("Orders", "Order", some "placed", "cancelled"), ("cancel", "Timeout")),
    (("Payments", "Invoice", none, "present"), ("issue", "Payments"))]

/-- The example map as `csd-export` writes it: `map` with its notes. -/
def exampleMap : Json := exampleNotes.annotate map.toJson

#guard match MapDoc.fromJson exampleMap with
  | .ok m => decide (m = map)
  | .error _ => false

/-- The number of times `p` occurs in `s`. -/
private def occurrences (s p : String) : Nat := (s.splitOn p).length - 1

/-- The number of descriptions of entity types in a map document. -/
private def entityDocCount (j : Json) : Nat :=
  match j.getObjVal? "contexts" with
  | .ok (.arr cs) => cs.foldl (init := 0) fun n c =>
      match c.getObjVal? "schema" >>= (·.getObjVal? "entityDocs") with
      | .ok (.obj kvs) => n + kvs.size
      | _ => n
  | _ => 0

-- Every note goes to an element of the map.
#guard occurrences exampleMap.compress "\"doc\":" ==
  exampleNotes.contexts.length + exampleNotes.fields.length + exampleNotes.arrows.length +
    exampleNotes.events.length + exampleNotes.eventFields.length + exampleNotes.valueTypes.length
#guard entityDocCount exampleMap == exampleNotes.entities.length
#guard occurrences exampleMap.compress "\"by\":" == exampleNotes.steps.length

/-- A finite state of the Customers kernel: two customers at one address. -/
def customersState : FinState LitK where
  sizes := [("Customer", 2), ("Address", 1)]
  refs := [(("Customer", "address"), [0, 0])]
  attrs := [(("Customer", "name"), [⟨.string, .text "Ada"⟩, ⟨.string, .text "Grace"⟩]),
    (("Address", "street"), [⟨.string, .text "Bahnhofstrasse 1"⟩]),
    (("Address", "city"), [⟨.string, .text "Bern"⟩])]

#guard customersState.check customers
#guard customersState.checkValueObjects customers
#guard roundTrip FinState.toJson (FinState.fromJson customers) customersState

/-! ## The sample -/

#guard roundTrip Schema.toJson Schema.fromJson deliveries
#guard roundTrip FinState.toJson (FinState.fromJson deliveries) deliveriesState
#guard roundTrip TypeList.toJson TypeList.fromJson valueTypes
#guard roundTrip Schema.toJson Schema.fromJson Structure.sales
#guard roundTrip Schema.toJson Schema.fromJson Structure.broken
#guard roundTrip FinState.toJson (FinState.fromJson Structure.sales) Structure.state
#guard roundTrip Schema.toJson Schema.fromJson Conversions.billing
-- JSON objects are sorted by key, so the round trip holds for the record literals
-- in normal form.
#guard roundTrip FinState.toJson (FinState.fromJson Conversions.billing)
  (Conversions.state.normalize valueTypes)

/-- The samples as the Julia side passes them on: their schemas, their states, and
the claims about them, with the list of value types of the map. -/
def sampleCertificate : Certificate where
  valueTypes := valueTypes
  schemas := [("Deliveries", deliveries), ("Sales", Structure.sales),
    ("Billing", Conversions.billing)]
  states := [("XDeliveries", "Deliveries", deliveriesState.normalize valueTypes),
    ("XSales", "Sales", Structure.state.normalize valueTypes),
    ("XBilling", "Billing", Conversions.state.normalize valueTypes)]
  claims := [.valueTypes, .wellFormed "Deliveries", .declared "Deliveries",
    .state "XDeliveries", .wellFormed "Sales", .declared "Sales", .state "XSales",
    .wellFormed "Billing", .declared "Billing", .state "XBilling"] ++
    Conversions.pathEqualities.map (fun (l, r) =>
      .pathEquality "Billing" (.entity "Invoice") l r) ++
    Conversions.conversions.map fun (v, l, x, y) => .conversion v l x y

#guard sampleCertificate.check

-- A state that breaks a key fails its claim, and the report names the two
-- entities.
#guard !({ sampleCertificate with
    states := [("XSales", "Sales", Structure.twoLines)] }).checkClaim (.state "XSales")
#guard ((({ sampleCertificate with states := [("XSales", "Sales", Structure.twoLines)] } :
    Certificate).explain (.state "XSales")).map (·.getObjValD "kind")) == [.str "key"]

/-! ## A converted field through the published language of Orders -/

/-- A state of Orders: a customer at an address, with an order placed at an instant
written with an offset. -/
def ordersState : FinState LitK where
  sizes := [("Customer", 1), ("Address", 1), ("Order", 1), ("OrderLine", 0), ("Product", 0)]
  refs := [(("Customer", "address"), [0]), (("Order", "customer"), [0]),
    (("Order", "billTo"), [0]), (("Order", "shipTo"), [0]), (("OrderLine", "order"), []),
    (("OrderLine", "product"), [])]
  attrs := [(("Customer", "name"), col .string [.text "Ada"]),
    (("Address", "street"), col .string [.text "Bahnhofstrasse 1"]),
    (("Address", "city"), col .string [.text "Bern"]),
    (("Order", "id"), col .uuid [.text "7c9e6679-7425-40de-944b-e07fc1f90ae7"]),
    (("Order", "placedAt"), col .timestamp [.text "2026-10-01T01:30:00+02:00"]),
    (("Order", "status"), col (.named "OrderStatus") [.text "placed"]),
    (("OrderLine", "quantity"), []), (("OrderLine", "unitPrice"), []),
    (("OrderLine", "sku"), []), (("Product", "sku"), []), (("Product", "name"), []),
    (("Product", "listPrice"), [])]

/-- Its restriction to the published language: the date of the order is the date
of its instant in UTC. -/
def publishedState : FinState LitK :=
  (ordersState.normalize valueTypes).vrestrictLit valueTypes Integration.ordersPublish
    Orders.published Orders.schema

#guard publishedState.attrCol "Order" "placedOn" = some (col .date [.text "2026-09-30"])

/-- The restriction along OrdersPL → Orders, as the Julia side claims it. -/
def publishCertificate : Certificate where
  valueTypes := valueTypes
  schemas := [("Orders", Orders.schema), ("OrdersPL", Orders.published)]
  states := [("XO", "Orders", ordersState.normalize valueTypes),
    ("XOPL", "OrdersPL", publishedState)]
  claims := [.valueTypes, .wellFormed "Orders", .wellFormed "OrdersPL",
    .translation "OrdersPL" "Orders" Integration.ordersPublish, .state "XO", .state "XOPL",
    .restriction "OrdersPL" "Orders" Integration.ordersPublish "XO" "XOPL"]

#guard publishCertificate.check

/-! ## Owner and consumer on the published language of Orders -/

/-- A state of Payments: the payer Ada at her address, and an invoice for the order
of `ordersState`, dated by the day the order was placed, in UTC. -/
def paymentsState : FinState LitK where
  sizes := [("Payer", 1), ("Address", 1), ("Invoice", 1), ("InvoiceLine", 0), ("Payment", 0),
    ("Refund", 0)]
  refs := [(("Payer", "address"), [0]), (("Invoice", "payer"), [0]), (("Invoice", "shipTo"), [0]),
    (("InvoiceLine", "invoice"), []), (("Payment", "invoice"), []), (("Refund", "payment"), []),
    (("Refund", "invoice"), [])]
  attrs := [(("Payer", "name"), col .string [.text "Ada"]),
    (("Address", "street"), col .string [.text "Bahnhofstrasse 1"]),
    (("Address", "city"), col .string [.text "Bern"]),
    (("Invoice", "orderId"), col .uuid [.text "7c9e6679-7425-40de-944b-e07fc1f90ae7"]),
    (("Invoice", "orderedOn"), col .date [.text "2026-09-30"]),
    (("InvoiceLine", "quantity"), []), (("InvoiceLine", "unitPrice"), []),
    (("InvoiceLine", "description"), []), (("Payment", "amount"), []),
    (("Payment", "paidOn"), []), (("Payment", "method"), []), (("Refund", "amount"), []),
    (("Refund", "issuedOn"), [])]

/-- The same payer and address, before the order is invoiced. -/
def paymentsNoInvoice : FinState LitK :=
  { paymentsState with
    sizes := paymentsState.sizes.map fun (p : String × Nat) =>
      if p.1 = "Invoice" then (p.1, 0) else p
    refs := paymentsState.refs.map fun (c : (String × String) × List Nat) =>
      if c.1.1 = "Invoice" then (c.1, []) else c
    attrs := paymentsState.attrs.map fun (c : (String × String) × List (Σ v, LitK v)) =>
      if c.1.1 = "Invoice" then (c.1, []) else c }

/-- The invoice dated by the day of the instant in its own offset. -/
def paymentsWrongDate : FinState LitK :=
  { paymentsState with
    attrs := paymentsState.attrs.map fun (c : (String × String) × List (Σ v, LitK v)) =>
      if c.1 = ("Invoice", "orderedOn") then (c.1, col .date [.text "2026-10-01"]) else c }

/-- The claim that a state of Orders and a state of Payments agree on the published
language of Orders. -/
def agrees (x y : String) : Claim :=
  .agreement "OrdersPL" "Orders" "Payments" Integration.ordersPublish Integration.ordersPayments
    x y

/-- The claim that a state of Payments conforms to a state of Orders on the
published language of Orders, with the components of the homomorphism. -/
def conforms (x y : String) (orders : List Nat) : Claim :=
  .conformance "OrdersPL" "Orders" "Payments" Integration.ordersPublish
    Integration.ordersPayments x y ⟨[("Customer", [0]), ("Address", [0]), ("Order", orders)]⟩

/-- Orders and Payments on the published language of Orders. With the invoice,
Payments holds what Orders publishes: the two states agree, and Payments conforms.
Before the invoice, Payments holds part of it: it conforms, and the two do not
agree. -/
def agreementCertificate : Certificate where
  valueTypes := valueTypes
  schemas := [("Orders", Orders.schema), ("OrdersPL", Orders.published),
    ("Payments", Payments.schema)]
  states := [("XO", "Orders", ordersState.normalize valueTypes),
    ("XP", "Payments", paymentsState.normalize valueTypes),
    ("XP0", "Payments", paymentsNoInvoice.normalize valueTypes),
    ("XP1", "Payments", paymentsWrongDate.normalize valueTypes)]
  claims := [.valueTypes, .state "XO", .state "XP", .state "XP0", agrees "XO" "XP",
    conforms "XO" "XP" [0], conforms "XO" "XP0" []]

#guard agreementCertificate.check

-- Before the invoice, the two states differ on the orders of the published language.
#guard !agreementCertificate.checkClaim (agrees "XO" "XP0")
#guard ((agreementCertificate.explain (agrees "XO" "XP0")).map fun p =>
    (p.getObjValD "kind", (p.getObjVal? "entity").toOption.getD (p.getObjValD "generator"))) ==
  [(.str "disagree", .str "Order"), (.str "disagree", .str "Order.customer"),
   (.str "disagree", .str "Order.billTo"), (.str "disagree", .str "Order.shipTo"),
   (.str "disagree", .str "Order.id"), (.str "disagree", .str "Order.placedOn")]

-- An invoice dated in the offset of the instant neither agrees nor conforms: a
-- morphism of states keeps values.
#guard !agreementCertificate.checkClaim (agrees "XO" "XP1")
#guard ((agreementCertificate.explain (agrees "XO" "XP1")).map fun p =>
    (p.getObjValD "kind", p.getObjValD "generator")) ==
  [(.str "disagree", .str "Order.placedOn")]
#guard !agreementCertificate.checkClaim (conforms "XO" "XP1" [0])
#guard ((agreementCertificate.explain (conforms "XO" "XP1" [0])).map (·.getObjValD "kind")) ==
  [.str "homomorphism"]

/-! ## The document as a context map -/

/-- The example document passes its claims and the conditions on the map: distinct
names, the arrows out of the kernel are inclusions, the two published languages go
to roots, and the map has no cycle. -/
theorem map_check : map.check = true := by decide +kernel

#guard map.conditions.all (·.2.1)

/-- The lifecycles reach their stages, Payments follows the published language of
Orders, and every policy holds. -/
theorem map_behaviour : map.behaviour.all (·.ok) = true := by decide +kernel

#guard map.behaviour.length == 9

/-- The example document as a context map on its contexts. -/
def documentMap : ContextMap map.Ctx := MapDoc.contextMap map_check

/-- Lax non-interference for the document: each of its contexts embeds into the lax
integration fully faithfully and injectively on objects. -/
theorem document_nonInterference (c : map.Ctx) :
    (documentMap.embed c).Full ∧ (documentMap.embed c).Faithful ∧
      Function.Injective (documentMap.embed c).obj :=
  MapDoc.nonInterference map_check c

/-- The published state with the date of the instant in its own offset, which is
not the date in UTC. -/
def wrongDate : FinState LitK :=
  { publishedState with
    attrs := publishedState.attrs.map fun (c : (String × String) × List (Σ v, LitK v)) =>
      if c.1 = ("Order", "placedOn") then (c.1, col .date [.text "2026-10-01"]) else c }

#guard !({ publishCertificate with
    states := [("XO", "Orders", ordersState.normalize valueTypes), ("XOPL", "OrdersPL", wrongDate)]
    } : Certificate).checkClaim
      (.restriction "OrdersPL" "Orders" Integration.ordersPublish "XO" "XOPL")

/-- The sample's schema as a context of a map document, with the list of value
types. -/
def sampleMap : MapDoc where
  valueTypes := valueTypes
  contexts := [("Deliveries", deliveries, false)]
  arrows := []

#guard sampleMap.report.getObjValD "failed" == (0 : Nat)
#guard ({ sampleMap with valueTypes := {} } : MapDoc).report.getObjValD "failed" == (1 : Nat)

-- The state as written fails the check of literals: its literals are not in
-- normal form.
#guard !deliveriesState.litsFit valueTypes
#guard (deliveriesState.litProblems valueTypes).length == 8

#guard ((deliveriesState.normalize valueTypes).attrCol "Delivery" "dispatchedAt").map
    (·.map (·.2)) == some [.text "2026-11-04T08:10:00Z", .null]
#guard ((deliveriesState.normalize valueTypes).attrCol "Delivery" "window").map
    (·.map (·.2)) == some [.text "PT1H30M", .text "PT2H"]

end DDD.Examples.Exchange
