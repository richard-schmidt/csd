import DDD.Beth
import DDD.Examples.OrderLifecycle

/-!
# Example: liveness of an order and its invoice

The asynchronous gluing of `OrderLifecycle.lean`, an order of Orders and the
invoice of Payments, with its runs.

- Steps: an order is placed, then paid and shipped, or cancelled before
  payment; an invoice is issued. The steps generate the orders of the stages,
  of presence and of the gluing (`async_generated`).
- Fair steps: `delivery`, the issue of the invoice, which the infrastructure
  guarantees once `OrderPlaced` is published; `timeout`, the cancellation of an
  order left unpaid. Payment is the customer's choice and is never fair.

Results:

- With delivery and the timeout fair, every placed order is inevitably paid,
  shipped or cancelled (`settled_inevitable`); with delivery alone it is not,
  since an order can stay placed and unpaid (`settled_not_inevitable`).
- With delivery fair, from every state, consistency is inevitable: the
  invoice catches up with the publication (`consistent_inevitable`).
- With every step fair, the policy of `OrderLifecycle.lean`, that an invoice of
  a placed order remains reachable, gives that the invoice is inevitably issued
  (`invoice_inevitable`), by `inevitably_of_not_not`.
- For any number of orders, with delivery and the timeout fair, every fair run
  from a state where all orders are placed reaches a state where all are
  settled and invoiced (`done_family`), from the check of one order.
- The data state `before` of `OrderLifecycle.lean`, before the invoice: the
  order 0 is inevitably settled and invoiced (`before_done`).
- Beth semantics over the fair runs, from a placed order without invoice: the
  disjunction "paid or cancelled" is forced (`paidOrCancelled_forced`), and
  neither side is (`paid_not_forced`, `cancelled_not_forced`): a fair run
  decides which side holds, and different fair runs decide differently
  (`toPaid`, `toCancelled`).
-/

namespace DDD.Examples.Liveness

open DDD
open DDD.Examples.OrderLifecycle (Stage stages orders invoices async published
  invoiceReachable policy_one before)

/-- The steps of an order. -/
def orderStep : Stage → Stage → Bool
  | .absent, .placed | .placed, .paid | .paid, .shipped | .placed, .cancelled => true
  | _, _ => false

theorem stages_generated : stages.GeneratedBy orderStep 3 := by decide

/-- An invoice is issued. -/
def invoiceStep : Bool → Bool → Bool
  | false, true => true
  | _, _ => false

theorem presence_generated : presence.GeneratedBy invoiceStep 1 := by decide

/-- The steps of the asynchronous gluing. -/
abbrev step : async.S → async.S → Bool :=
  comma.step orders.present invoices.present orderStep invoiceStep

theorem async_generated : async.GeneratedBy step 4 := by decide

/-! ## Fair steps -/

/-- The cancellation of an order left unpaid. -/
def timeout : Stage → Stage → Bool
  | .placed, .cancelled => true
  | _, _ => false

/-- No step of the order is fair. -/
def none : Stage → Stage → Bool := fun _ _ => false

/-- The issue of the invoice is fair. -/
abbrev delivery : async.S → async.S → Bool :=
  comma.step orders.present invoices.present none invoiceStep

/-- The issue of the invoice and the timeout are fair. -/
abbrev deliveryAndTimeout : async.S → async.S → Bool :=
  comma.step orders.present invoices.present timeout invoiceStep

/-! ## One order -/

/-- The order is paid, shipped or cancelled. -/
def settled (q : async.S) : Bool :=
  q.1.1 == .paid || q.1.1 == .shipped || q.1.1 == .cancelled

theorem settled_stuck :
    ∀ q : async.S, published q = true → stuck async deliveryAndTimeout settled q 9 = ∅ := by
  decide

theorem settled_inevitable (q : async.S) (hq : published q = true) :
    Inevitably step deliveryAndTimeout settled q :=
  inevitably_of_stuck async_generated.1 (settled_stuck q hq)

/-- Without the timeout, the order can stay placed: the run that stays there is
fair for delivery. -/
theorem settled_not_inevitable :
    ¬ Inevitably step delivery settled ⟨(.placed, true), by decide⟩ :=
  not_inevitably_of_stays (by decide) (by decide)

theorem consistent_stuck :
    ∀ q : async.S, stuck async delivery (comma.consistent _ _) q 9 = ∅ := by
  decide

theorem consistent_inevitable (q : async.S) :
    Inevitably step delivery (comma.consistent _ _) q :=
  inevitably_of_stuck async_generated.1 (consistent_stuck q)

/-- With every step fair, the invoice of a placed order is inevitably issued:
recoverability, the policy of `OrderLifecycle.lean`, becomes inevitability. -/
theorem invoice_inevitable (q : async.S) (hq : published q = true) :
    Inevitably step step (Formula.always fun q : async.S => q.1.2).holds q := by
  apply inevitably_of_not_not async_generated
  have h := policy_one q
  simp only [Formula.holds, decide_eq_true_eq] at h
  exact h q (async.refl q) fun r hr => present_fst_mono _ _ q r hr hq

/-! ## Any number of orders -/

/-- Settled and invoiced: a condition that persists. -/
def done (q : async.S) : Bool := settled q && q.1.2

theorem done_mono : ∀ q r : async.S, async.le q r = true → done q = true → done r = true := by
  decide

theorem done_stuck :
    ∀ q : async.S, published q = true → stuck async deliveryAndTimeout done q 9 = ∅ := by
  decide

theorem done_inevitable (q : async.S) (hq : published q = true) :
    Inevitably step deliveryAndTimeout done q :=
  inevitably_of_stuck async_generated.1 (done_stuck q hq)

/-- In a family of `n` orders, every fair run from a state where all orders are
placed reaches a state where all are settled and invoiced. -/
theorem done_family (n : ℕ) (s : (StateSpace.pi (Fin n) async).S)
    (hs : ∀ i, published (s i) = true) :
    Inevitably (StateSpace.pi.step step) (StateSpace.pi.step deliveryAndTimeout)
      (fun t => decide (∀ i, done (t i) = true)) s :=
  inevitably_pi async_generated.1 done done_mono s fun i => done_inevitable (s i) (hs i)

/-! ## The data state before the invoice -/

/-- In the state of Orders and Payments before the invoice, the order 0 is
inevitably settled and invoiced. -/
theorem before_done :
    Inevitably (StateSpace.pi.step step) (StateSpace.pi.step deliveryAndTimeout)
      (fun t => done (t 0)) before :=
  inevitably_proj before 0 (done_inevitable (before 0) (by decide +kernel))

/-! ## Beth semantics -/

/-- The order is paid, or shipped after payment. -/
def paid (q : async.S) : Bool := q.1.1 == .paid || q.1.1 == .shipped

/-- The order is cancelled. -/
def cancelled (q : async.S) : Bool := q.1.1 == .cancelled

/-- An order placed, without invoice. -/
def placedNoInvoice : async.S := ⟨(.placed, false), by decide⟩

/-- The fair runs for delivery and the timeout. -/
abbrev fairRuns (r : Run step) : Prop := r.Fair deliveryAndTimeout

theorem settled_split : ∀ q : async.S, settled q = true →
    (Formula.always paid).holds q = true ∨ (Formula.always cancelled).holds q = true := by
  decide

/-- From a placed order, every fair run reaches a node that forces "paid" or one
that forces "cancelled". -/
theorem paidOrCancelled_forced :
    (LocalFormula.or (.always paid) (.always cancelled)).beth fairRuns
      (Node.root step placedNoInvoice) := by
  intro r hR hr
  obtain ⟨n, hn⟩ :=
    settled_inevitable placedNoInvoice (by decide) r (Run.through_root.mp hr) hR
  refine ⟨n, r.prefix_le hr (Nat.zero_le n), ?_⟩
  rcases settled_split _ hn with h | h
  · exact Or.inl (beth_always_of_holds h)
  · exact Or.inr (beth_always_of_holds h)

/-- A fair run that issues the invoice and is cancelled. -/
def toCancelled : Run step where
  state
    | 0 => placedNoInvoice
    | 1 => ⟨(.placed, true), by decide⟩
    | _ => ⟨(.cancelled, true), by decide⟩
  next
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => Or.inl rfl

/-- A fair run that issues the invoice and is paid. -/
def toPaid : Run step where
  state
    | 0 => placedNoInvoice
    | 1 => ⟨(.placed, true), by decide⟩
    | _ => ⟨(.paid, true), by decide⟩
  next
    | 0 => by decide
    | 1 => by decide
    | _ + 2 => Or.inl rfl

theorem toCancelled_fair : fairRuns toCancelled :=
  Run.fair_of_stays _ 2 (fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rfl) (by decide)

theorem toPaid_fair : fairRuns toPaid :=
  Run.fair_of_stays _ 2 (fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rfl) (by decide)

/-- "Paid" is not forced: the fair run `toCancelled` never reaches it. -/
theorem paid_not_forced :
    ¬ (LocalFormula.always paid).beth fairRuns (Node.root step placedNoInvoice) := by
  rw [beth_always_root]
  intro h
  obtain ⟨n, hn⟩ := h toCancelled rfl toCancelled_fair
  match n, hn with
  | 0, hn => exact absurd hn (by decide)
  | 1, hn => exact absurd hn (by decide)
  | m + 2, hn =>
      have h2 : toCancelled.state (m + 2) = ⟨(.cancelled, true), by decide⟩ := rfl
      rw [h2] at hn
      exact absurd hn (by decide)

/-- "Cancelled" is not forced: the fair run `toPaid` never reaches it. -/
theorem cancelled_not_forced :
    ¬ (LocalFormula.always cancelled).beth fairRuns (Node.root step placedNoInvoice) := by
  rw [beth_always_root]
  intro h
  obtain ⟨n, hn⟩ := h toPaid rfl toPaid_fair
  match n, hn with
  | 0, hn => exact absurd hn (by decide)
  | 1, hn => exact absurd hn (by decide)
  | m + 2, hn =>
      have h2 : toPaid.state (m + 2) = ⟨(.paid, true), by decide⟩ := rfl
      rw [h2] at hn
      exact absurd hn (by decide)

end DDD.Examples.Liveness
