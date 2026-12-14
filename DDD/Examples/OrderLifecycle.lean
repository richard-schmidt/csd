import DDD.Lifecycle
import DDD.Examples.Events
import Mathlib.Tactic.DeriveFintype

/-!
# Example: the lifecycle of an order, its publication and its invoice

Orders, its published language OrdersPL and Payments, with their schemas, their
translations and the data states of `Events.lean`, as abstract state spaces.

- `orders`: the lifecycle of an order of Orders, read from its `status`, a value
  of `OrderStatus`: absent, placed, then paid and shipped, or cancelled before
  payment. `invoices`: the presence of an invoice of Payments. OrdersPL is read
  by presence, and along `ordersPublish` and `ordersPayments` its order is the
  order of Orders and the invoice of Payments (`Lifecycle.present_view`).
- `async` and `sync`: one order and its invoice, glued asynchronously and
  synchronously. Payments follows the published language
  (`invoices_follow`), and Orders explains every earlier publication
  (`orders_explains`).
- The policy over the event type `OrderPlaced`: for every occurrence, emitted so
  far or later, an invoice of its order remains reachable (`policy`,
  `policySync`). It holds in every state of both gluings, for any number of
  orders (`policy_holds`, `policySync_holds`), from the check of one order. The
  policy that every placed order is paid for good fails: an order can be
  cancelled (`paid_not_policy`).
- Data: before the invoice, the states of Orders and Payments give an
  asynchronous state (`before`), where the occurrence `placed` of `OrderPlaced`
  names a present order (`placed_present`) and the invoice is missing
  (`before_inconsistent`). With the invoice, the two states agree on OrdersPL, so
  they give a synchronous state (`after`), from `Events.views_eq`; it is reachable
  from the first (`before_le_after`).
-/

namespace DDD.Examples.OrderLifecycle

open DDD
open DDD.Examples.Events (ordersX paymentsX paymentsX₀ placed placed_orders views_eq
  orderPlaced_check)

/-! ## The lifecycle of an order -/

/-- The stages of an order: the values of `OrderStatus`, and absent. -/
inductive Stage
  | absent
  | placed
  | paid
  | shipped
  | cancelled
  deriving DecidableEq, Fintype, Repr

namespace Stage

def le : Stage → Stage → Bool
  | absent, _ => true
  | placed, placed | placed, paid | placed, shipped | placed, cancelled => true
  | paid, paid | paid, shipped => true
  | shipped, shipped | cancelled, cancelled => true
  | _, _ => false

/-- The stage of a literal of `OrderStatus`. -/
def ofLit : Lit → Stage
  | .text "placed" => placed
  | .text "paid" => paid
  | .text "shipped" => shipped
  | .text "cancelled" => cancelled
  | _ => absent

end Stage

def stages : StateSpace where
  S := Stage
  le := Stage.le
  refl := by decide
  trans := by decide

/-- The stage of the order `i` of a state of Orders: its status, and absent
when there is no order `i`. -/
def readOrder (X : FinState LitK) (i : ℕ) : Stage :=
  if i < X.size "Order" then
    match (X.attrCol "Order" "status").bind (·[i]?) with
    | some ⟨_, l⟩ => Stage.ofLit l
    | none => .absent
  else .absent

def orders : Lifecycle where
  stages := stages
  root := "Order"
  absent := Stage.absent
  absent_le := by decide
  only_absent := by decide
  read := readOrder

/-- The invoices of Payments, by presence. -/
def invoices : Lifecycle := Lifecycle.byPresence "Invoice"

/-! ## One order -/

abbrev async := comma orders.present invoices.present
abbrev sync := pullback orders.present invoices.present

theorem invoices_follow : Follows invoices.present := by decide

theorem orders_explains : Explains orders.present := by decide

/-- The order is published, and the occurrence of `OrderPlaced` emitted. -/
def published (q : async.S) : Bool := orders.present.map q.1.1

/-- An invoice can always be issued, and then stays. -/
def invoiceReachable : Formula async := (Formula.always fun q : async.S => q.1.2).not.not

theorem policy_one :
    ∀ q : async.S, ((Formula.always published).imp invoiceReachable).holds q = true := by
  decide

def publishedSync (q : sync.S) : Bool := orders.present.map q.1.1

def invoiceReachableSync : Formula sync := (Formula.always fun q : sync.S => q.1.2).not.not

theorem policySync_one :
    ∀ q : sync.S, ((Formula.always publishedSync).imp invoiceReachableSync).holds q = true := by
  decide

/-- The order is paid, or shipped after payment. -/
def paid (q : async.S) : Bool := q.1.1 == .paid || q.1.1 == .shipped

/-- That every placed order is paid for good is not a policy that holds: from a
placed order, a cancelled one is reachable. -/
theorem paid_not_policy :
    ((Formula.always published).imp (Formula.always paid).not.not).holds
      ⟨(.placed, false), by decide⟩ = false := by
  decide

/-! ## Any number of orders -/

/-- For every occurrence of `OrderPlaced`, emitted so far or later, an invoice of
its order remains reachable: in the asynchronous system of `n` orders. -/
def policy (n : ℕ) : Formula (StateSpace.pi (Fin n) async) :=
  .every (occurrences orders.present invoices.present n) fun i =>
    .pull (StateSpace.pi.proj async i) invoiceReachable

theorem policy_holds (n : ℕ) (s : (StateSpace.pi (Fin n) async).S) :
    (policy n).holds s = true :=
  (Formula.holds_every_alive _ _ _ _).mpr fun i => policy_one (s i)

/-- The same in the synchronous system. -/
def policySync (n : ℕ) : Formula (StateSpace.pi (Fin n) sync) :=
  .every (occurrencesSync orders.present invoices.present n) fun i =>
    .pull (StateSpace.pi.proj sync i) invoiceReachableSync

theorem policySync_holds (n : ℕ) (s : (StateSpace.pi (Fin n) sync).S) :
    (policySync n).holds s = true :=
  (Formula.holds_every_alive _ _ _ _).mpr fun i => policySync_one (s i)

/-! ## The data states -/

theorem orders_reads : orders.Reads 2 ordersX := by decide +kernel

theorem ordersX_stages : orders.read ordersX 0 = .placed ∧ orders.read ordersX 1 = .absent := by
  decide +kernel

/-- Before the invoice: the view of Payments on OrdersPL has no order, the
publication has one. -/
theorem payments_behind :
    (paymentsX₀.vrestrictLit Exchange.valueTypes Integration.ordersPayments Orders.published
        Payments.schema).size "Order" ≤
      (ordersX.vrestrictLit Exchange.valueTypes Integration.ordersPublish Orders.published
        Orders.schema).size "Order" := by
  decide +kernel

/-- The states of Orders and Payments before the invoice, as an asynchronous
state of two orders. -/
def before : (StateSpace.pi (Fin 2) async).S :=
  asyncState orders invoices 2 ordersX paymentsX₀
    (Lifecycle.present_le_of_size_le Exchange.valueTypes Integration.ordersPublish
      Integration.ordersPayments (by decide) rfl rfl orders_reads
      (Lifecycle.byPresence_reads _ _ _) payments_behind)

/-- The occurrence `placed` of `OrderPlaced` names the order 0, which is present:
it is an occurrence emitted so far in `before`. -/
theorem placed_present :
    (occurrences orders.present invoices.present 2).ext before (0 : Fin 2) = true :=
  Lifecycle.occurrence_present orderPlaced_check placed_orders (r := "order") (e := "Order")
    (by decide) rfl orders_reads (i := 0) (by decide)

/-- The invoice of the order is missing. -/
theorem before_inconsistent : comma.consistent _ _ (before 0) = false := by decide +kernel

/-- With the invoice, Orders and Payments agree on OrdersPL: a synchronous state. -/
def after : (StateSpace.pi (Fin 2) sync).S :=
  syncState orders invoices 2 ordersX paymentsX
    (Lifecycle.present_eq_of_agree Exchange.valueTypes Integration.ordersPublish
      Integration.ordersPayments (by decide) rfl rfl orders_reads
      (Lifecycle.byPresence_reads _ _ _) views_eq)

/-- Issuing the invoice leads from the first state to the second. -/
theorem before_le_after :
    (StateSpace.pi (Fin 2) async).le before
      (fun i => (pullback.toComma orders.present invoices.present).map (after i)) = true := by
  decide +kernel

theorem policy_before : (policy 2).holds before = true := policy_holds 2 before

theorem policySync_after : (policySync 2).holds after = true := policySync_holds 2 after

end DDD.Examples.OrderLifecycle
