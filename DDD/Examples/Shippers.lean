import DDD.MapCheck

/-!
# Example: policies over the whole map

The map of the toy model of csd-editor, with a chain: Orders publishes OrdersPL,
which two shippers read, Shipping and EagerShipping; Shipping publishes ShippingPL,
which Notifications reads. Every consumer glues asynchronously. Each context
declares the lifecycle of its root, with the stages of its view of the published
language: an order is placed, waits for its payment, and is paid or cancelled;
OrdersPL hides the wait. Shipping creates its shipment once the order is paid,
EagerShipping as soon as it is placed. ShippingPL publishes a shipment waiting,
cancelled, pending or shipped, and Notifications notifies the customer of a
shipped shipment. The eager shipper drops a pending shipment of an order
cancelled after it started.

The policies of OrdersPL on `Order` name parts that no arrow glues directly, so
`csd-check` checks them on the states of one aggregate of the whole map, the
families of stages of the four lifecycles (`MapDoc.wholeSpace`):

- `notifiedPaid`: a customer is notified only of shipments of paid orders,
  through OrdersPL, Shipping and ShippingPL;
- `shippersAgree`: no shipper ships an order that the other has seen cancelled;
- `paidNotified`: the customer of a paid order is inevitably notified, every step
  of the shippers and of Notifications being fair;
- `bothShipped`: once the customer is notified, the eager shipper has shipped. It
  fails: the eager shipper may lag behind, and the report gives the state of the
  four parts.

The pairwise claims of item 21 hold: each consumer follows its published
language, and the stages of each owner go to the published ones.
-/

set_option linter.hashCommand false

namespace DDD.Examples.Shippers

open DDD Lean

/-- The stages of each lifecycle, and the tables that publish them and read
them. -/
def valueTypes : TypeList where
  decls := [("OrderStatus", .enum ["placed", "paymentPending", "paid", "cancelled"]),
    ("PublishedStatus", .enum ["placed", "paid", "cancelled"]),
    ("ShipmentStatus", .enum ["waitingPlaced", "waitingPaid", "waitingCancelled", "pending",
      "shipped"]),
    ("EagerShipmentStatus", .enum ["waitingPlaced", "waitingPaid", "waitingCancelled",
      "pendingPlaced", "pendingPaid", "pendingCancelled", "shipped"]),
    ("PublishedShipmentStatus", .enum ["waiting", "cancelled", "pending", "shipped"]),
    ("NoticeStatus", .enum ["watching", "dropped", "ready", "notified"])]
  tables := [
    ⟨"published", .named "OrderStatus", .named "PublishedStatus",
      [("placed", "placed"), ("paymentPending", "placed"), ("paid", "paid"),
        ("cancelled", "cancelled")]⟩,
    ⟨"view", .named "ShipmentStatus", .named "PublishedStatus",
      [("waitingPlaced", "placed"), ("waitingPaid", "paid"), ("waitingCancelled", "cancelled"),
        ("pending", "paid"), ("shipped", "paid")]⟩,
    ⟨"eagerView", .named "EagerShipmentStatus", .named "PublishedStatus",
      [("waitingPlaced", "placed"), ("waitingPaid", "paid"), ("waitingCancelled", "cancelled"),
        ("pendingPlaced", "placed"), ("pendingPaid", "paid"), ("pendingCancelled", "cancelled"),
        ("shipped", "paid")]⟩,
    ⟨"shipmentPublished", .named "ShipmentStatus", .named "PublishedShipmentStatus",
      [("waitingPlaced", "waiting"), ("waitingPaid", "waiting"),
        ("waitingCancelled", "cancelled"), ("pending", "pending"), ("shipped", "shipped")]⟩,
    ⟨"noticeView", .named "NoticeStatus", .named "PublishedShipmentStatus",
      [("watching", "waiting"), ("dropped", "cancelled"), ("ready", "pending"),
        ("notified", "shipped")]⟩]

#guard valueTypes.checkSound

/-- A schema of one root with a status. -/
def rootSchema (root status : String) : Schema where
  entities := [root]
  attrs := [⟨"status", root, .named status⟩]

def contexts : List (String × Schema × Bool) :=
  [("OrdersPL", rootSchema "Order" "PublishedStatus", false),
   ("Orders", rootSchema "Order" "OrderStatus", false),
   ("Shipping", rootSchema "Shipment" "ShipmentStatus", false),
   ("EagerShipping", rootSchema "Shipment" "EagerShipmentStatus", false),
   ("ShippingPL", rootSchema "Shipment" "PublishedShipmentStatus", false),
   ("Notifications", rootSchema "Notice" "NoticeStatus", false)]

/-- The translation of a root with a status: the root of the source to `root`, and
its status to the status of `root` through `table`. -/
def statusTranslation (src root table : String) : Translation where
  entities := if src == root then [] else [(src, root)]
  gens := [⟨src, "status", ["status", table]⟩]

def arrows : List (String × String × String × Translation) :=
  [("ordersPL_orders", "OrdersPL", "Orders", statusTranslation "Order" "Order" "published"),
   ("ordersPL_shipping", "OrdersPL", "Shipping", statusTranslation "Order" "Shipment" "view"),
   ("ordersPL_eagerShipping", "OrdersPL", "EagerShipping",
     statusTranslation "Order" "Shipment" "eagerView"),
   ("shippingPL_shipping", "ShippingPL", "Shipping",
     statusTranslation "Shipment" "Shipment" "shipmentPublished"),
   ("shippingPL_notifications", "ShippingPL", "Notifications",
     statusTranslation "Shipment" "Notice" "noticeView")]

/-- A step between two stages. -/
def step (source : Option String) (target : String) (fair : Bool := false) : StepDecl :=
  { source, target, fair }

/-- The lifecycle of an order: the wait for payment ends by a timeout, a fair step.
Every order ends paid or cancelled. -/
def orderLifecycle : LifecycleDecl where
  root := "Order"
  attr := some "status"
  steps := [step none "placed", step "placed" "paymentPending" true,
    step "paymentPending" "paid", step "placed" "cancelled",
    step "paymentPending" "cancelled" true]
  policies := [{ name := "settled", when := .present "Orders",
                 claim := .inevitably (.stage "Orders" ["paid", "cancelled"]) }]

def publishedOrderLifecycle : LifecycleDecl where
  root := "Order"
  attr := some "status"
  steps := [step none "placed", step "placed" "paid", step "placed" "cancelled"]

def shipmentLifecycle : LifecycleDecl where
  root := "Shipment"
  attr := some "status"
  steps := [step none "waitingPlaced" true, step "waitingPlaced" "waitingPaid" true,
    step "waitingPlaced" "waitingCancelled" true, step "waitingPaid" "pending" true,
    step "pending" "shipped" true]

def eagerShipmentLifecycle : LifecycleDecl where
  root := "Shipment"
  attr := some "status"
  steps := [step none "waitingPlaced" true, step "waitingPlaced" "waitingPaid" true,
    step "waitingPlaced" "waitingCancelled" true, step "waitingPlaced" "pendingPlaced" true,
    step "waitingPaid" "pendingPaid" true, step "pendingPlaced" "pendingPaid" true,
    step "pendingPlaced" "pendingCancelled" true, step "pendingPaid" "shipped" true]

def publishedShipmentLifecycle : LifecycleDecl where
  root := "Shipment"
  attr := some "status"
  steps := [step none "waiting", step "waiting" "cancelled", step "waiting" "pending",
    step "pending" "shipped"]

def noticeLifecycle : LifecycleDecl where
  root := "Notice"
  attr := some "status"
  steps := [step none "watching" true, step "watching" "dropped" true,
    step "watching" "ready" true, step "ready" "notified" true]

/-- The policies of OrdersPL over the whole map. -/
def wholePolicies : List Policy :=
  [{ name := "notifiedPaid",
     claim := .holds (.always (.not (.and (.stage "Notifications" ["notified"])
       (.not (.stage "Orders" ["paid"]))))) },
   { name := "shippersAgree",
     claim := .holds (.always (.not (.or
       (.and (.stage "Shipping" ["shipped"]) (.stage "EagerShipping" ["waitingCancelled"]))
       (.and (.stage "EagerShipping" ["shipped"]) (.stage "Shipping" ["waitingCancelled"]))))) },
   { name := "paidNotified", when := .stage "Orders" ["paid"],
     claim := .inevitably (.stage "Notifications" ["notified"]) },
   { name := "bothShipped", when := .stage "Notifications" ["notified"],
     claim := .holds (.always (.stage "EagerShipping" ["shipped"])) }]

def map : MapDoc where
  valueTypes := valueTypes
  contexts := contexts
  arrows := arrows
  published := ["ordersPL_orders", "shippingPL_shipping"]
  lifecycles := [("OrdersPL", publishedOrderLifecycle), ("Orders", orderLifecycle),
    ("Shipping", shipmentLifecycle), ("EagerShipping", eagerShipmentLifecycle),
    ("ShippingPL", publishedShipmentLifecycle), ("Notifications", noticeLifecycle)]
  asynchronous := ["ordersPL_shipping", "ordersPL_eagerShipping", "shippingPL_notifications"]
  languagePolicies := wholePolicies.map fun p => ("OrdersPL", "Order", p)

#guard map.check

/-- The claims about behaviour, computed once for the checks below. -/
def report : List BehaviourClaim := map.behaviour

-- One claim fails, the policy that the eager shipper has shipped.
#guard (report.filter (!·.ok)).map (·.describe) ==
  ["the policy bothShipped of Order in OrdersPL holds over the whole map"]

#guard report.length == 19

-- The states of one aggregate of the whole map: families of stages of the four
-- lifecycles, 121 of the 1200 agreeing along every arrow.
#guard match map.wholeSpace "OrdersPL" "Order" with
  | .ok sp => sp.parts.map (fun c => c.1) == ["Orders", "Shipping", "EagerShipping",
      "Notifications"] && sp.states.length == 121
  | .error _ => false

-- The state that the report gives for `bothShipped`: the customer notified, the
-- eager shipper not yet started.
#guard ((report.filter (!·.ok)).flatMap (·.problems)).map
    (fun j => (j.getObjValD "state").compress) ==
  ["{\"EagerShipping\":\"absent\",\"Notifications\":\"notified\",\
    \"Orders\":\"paid\",\"Shipping\":\"shipped\"}"]

#guard match Json.parse map.toJson.compress >>= MapDoc.fromJson with
  | .ok m => m == map
  | .error _ => false

end DDD.Examples.Shippers
