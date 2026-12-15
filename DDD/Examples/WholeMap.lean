import DDD.MapSpace
import DDD.Examples.Behaviour

/-!
# Example: an order read by several consumers

The owner, the published language and the two shippers of
`Examples/Behaviour.lean`, and a third consumer, `refunds`, which refunds
cancelled orders and has no move for a payment. Each diagram is a
`MapDiagram.star` over `publish`.

- The two shippers, glued asynchronously: no shipper ships an order that the other
  has seen cancelled (`shippers_safe`). The policy names both consumers; no gluing
  of `Examples/Behaviour.lean` states it. The restriction to `shipping` follows
  (`shippers_toShipping_follows`), so the policy `async.safe` of that gluing says
  the same on the whole map (`shippers_async_safe`), where it holds everywhere
  (`shippers_async_safe_all`).
- The eager shipper and `refunds`, glued synchronously, each follow a different
  branch of the published stages. From a placed order whose eager shipment exists
  and that `refunds` has seen placed, the order can never end paid or cancelled
  (`syncBranches_not_done`), although with either consumer alone it always can
  (`syncEager_done`, `syncRefunds_done`). The owner part of the whole map does not
  follow (`syncBranches_owner_not_follows`), and neither consumer follows
  (`eagerView_not_follows`, `refundView_not_follows`).
- The same consumers glued asynchronously: the owner part follows
  (`asyncBranches_owner_follows`, by `MapDiagram.star.owner_follows`), so whatever
  the owner alone can always reach, the whole map can (`asyncBranches_done`).
-/

namespace DDD.Examples.WholeMap

open DDD DDD.Examples.Behaviour

/-! ## A consumer that refunds cancelled orders -/

inductive Refund
  | absent
  | placed
  | cancelled
  | refunded
  deriving DecidableEq, Fintype, Repr

namespace Refund

def view : Refund → Published
  | absent => .absent
  | placed => .placed
  | cancelled => .cancelled
  | refunded => .cancelled

def le : Refund → Refund → Bool
  | absent, _ => true
  | placed, placed | placed, cancelled | placed, refunded => true
  | cancelled, cancelled | cancelled, refunded | refunded, refunded => true
  | _, _ => false

end Refund

def refunds : StateSpace where
  S := Refund
  le := Refund.le
  refl := by decide
  trans := by decide

def refundView : StateMap refunds published := ⟨Refund.view, by decide⟩

/-- A placed order can be paid, which `refunds` cannot follow. -/
theorem refundView_not_follows : ¬ Follows refundView := by decide

/-! ## Two shippers -/

/-- The consumers: `false` is `shipping`, `true` is `eagerShipping`. -/
def shipperSpace : Bool → StateSpace
  | false => shipping
  | true => eagerShipping

def shipperView : ∀ i, StateMap (shipperSpace i) published
  | false => view
  | true => eagerView

/-- The two shippers, glued asynchronously. -/
abbrev shippers := MapDiagram.star publish shipperSpace shipperView fun _ => true

def shippers.order (x : shippers.space.S) : Order := x.1 none
def shippers.ship (x : shippers.space.S) : Ship := x.1 (some false)
def shippers.eager (x : shippers.space.S) : EagerShip := x.1 (some true)

theorem shippers.views (x : shippers.space.S) :
    Published.le (Ship.view (shippers.ship x)) (Order.publish (shippers.order x)) = true ∧
      Published.le (EagerShip.view (shippers.eager x)) (Order.publish (shippers.order x)) =
        true := by
  have h₁ := (MapDiagram.star.agrees_iff publish x.1 false).mp (x.2 false)
  have h₂ := (MapDiagram.star.agrees_iff publish x.1 true).mp (x.2 true)
  simp only [MapDiagram.star.Agrees, ↓reduceIte] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Neither shipper has shipped an order that the other has seen cancelled. -/
def safeAt (s : Ship) (e : EagerShip) : Bool :=
  !((s == .shipped && EagerShip.view e == .cancelled) ||
    (e == .shipped && Ship.view s == .cancelled))

/-- No shipper ships an order that the other has seen cancelled. -/
def shippers.safe : Formula shippers.space :=
  .always fun x => safeAt (shippers.ship x) (shippers.eager x)

theorem safe_of_views : ∀ (o : Order) (s : Ship) (e : EagerShip),
    Published.le (Ship.view s) (Order.publish o) = true →
    Published.le (EagerShip.view e) (Order.publish o) = true → safeAt s e = true := by
  decide

theorem shippers_safe (x : shippers.space.S) : shippers.safe.holds x = true := by
  simp only [shippers.safe, Formula.holds, decide_eq_true_eq]
  intro y _
  exact safe_of_views _ _ _ (shippers.views y).1 (shippers.views y).2

theorem shippers_toShipping_follows : Follows (shippers.toComma false rfl) :=
  MapDiagram.star.toComma_follows publish false rfl fun _ _ hj => Bool.noConfusion hj

/-- The policy of the gluing with `shipping` says the same on the whole map. -/
theorem shippers_async_safe (x : shippers.space.S) :
    (Formula.along (shippers.toComma false rfl) async.safe).holds x =
      async.safe.holds ((shippers.toComma false rfl).map x) :=
  Formula.holds_along shippers_toShipping_follows _ x

theorem async_start_le : ∀ q : async.S, async.le async.start q = true := by decide

theorem shippers_async_safe_all (x : shippers.space.S) :
    (Formula.along (shippers.toComma false rfl) async.safe).holds x = true := by
  rw [shippers_async_safe]
  exact async.safe.holds_mono (async_start_le _) async_safe

/-! ## Two consumers on different branches -/

/-- The consumers: `false` is `eagerShipping`, `true` is `refunds`. -/
def branchSpace : Bool → StateSpace
  | false => eagerShipping
  | true => refunds

def branchView : ∀ i, StateMap (branchSpace i) published
  | false => eagerView
  | true => refundView

abbrev syncBranches := MapDiagram.star publish branchSpace branchView fun _ => false
abbrev asyncBranches := MapDiagram.star publish branchSpace branchView fun _ => true

/-- The order is paid or cancelled. -/
def Order.done (o : Order) : Bool := o == .paid || o == .cancelled

/-- From every state reachable, the order can end paid or cancelled. -/
def ownerDone : Formula orders := (Formula.always Order.done).not.not

theorem orders_done : ∀ o, ownerDone.holds o = true := by decide

/-- With the eager shipper alone, a placed order whose shipment exists can always
end paid or cancelled. -/
theorem syncEager_done :
    (Formula.along (pullback.fst publish eagerView) ownerDone).holds
      ⟨(.placed, .pendingPlaced), rfl⟩ = true := by
  decide

/-- With `refunds` alone, a placed order that it has seen placed can always end
paid or cancelled. -/
theorem syncRefunds_done :
    (Formula.along (pullback.fst publish refundView) ownerDone).holds
      ⟨(.placed, .placed), rfl⟩ = true := by
  decide

/-- A placed order, its eager shipment created, seen placed by `refunds`. -/
def syncBranches.start : syncBranches.space.S :=
  ⟨fun c => match c with
    | none => (Order.placed : Order)
    | some false => (EagerShip.pendingPlaced : EagerShip)
    | some true => (Refund.placed : Refund), by decide⟩

theorem syncBranches.views (x : syncBranches.space.S) :
    Order.publish (x.1 none) = EagerShip.view (x.1 (some false)) ∧
      Order.publish (x.1 none) = Refund.view (x.1 (some true)) := by
  have h₁ := (MapDiagram.star.agrees_iff publish x.1 false).mp (x.2 false)
  have h₂ := (MapDiagram.star.agrees_iff publish x.1 true).mp (x.2 true)
  simp only [MapDiagram.star.Agrees, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Above the stuck state, the eager shipper sees the order placed or paid, and
`refunds` placed or cancelled, so the order stays placed or waiting for its
payment. -/
theorem branches_stuck : ∀ (o : Order) (e : EagerShip) (r : Refund),
    Order.le .placed o = true → EagerShip.le .pendingPlaced e = true →
    Refund.le .placed r = true → Order.publish o = EagerShip.view e →
    Order.publish o = Refund.view r → Order.done o = false := by
  decide

/-- The two synchronous consumers stop the owner: the policy that the order can
always end paid or cancelled fails on the whole map. -/
theorem syncBranches_not_done :
    (Formula.along (syncBranches.proj none) ownerDone).holds syncBranches.start = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [show Formula.along (syncBranches.proj none) ownerDone =
      (Formula.always fun x => Order.done ((syncBranches.proj none).map x)).not.not from rfl,
    Formula.holds_not_not] at h
  obtain ⟨z, hz, hd⟩ := h syncBranches.start (syncBranches.space.refl _)
  have hz' := (syncBranches.space_le _ _).mp hz
  simp only [Formula.holds, decide_eq_true_eq] at hd
  have hdone : Order.done (z.1 none) = true := hd z (syncBranches.space.refl _)
  have hv := syncBranches.views z
  rw [branches_stuck (z.1 none) (z.1 (some false)) (z.1 (some true)) (hz' none)
    (hz' (some false)) (hz' (some true)) hv.1 hv.2] at hdone
  exact Bool.false_ne_true hdone

/-- The owner part of the synchronous whole map does not follow: if it did, the
policy would say the same as for the owner alone. -/
theorem syncBranches_owner_not_follows : ¬ Follows (syncBranches.proj none) := fun h => by
  have := syncBranches_not_done
  rw [Formula.holds_along h, orders_done] at this
  exact Bool.noConfusion this

theorem asyncBranches_owner_follows : Follows (asyncBranches.proj none) :=
  MapDiagram.star.owner_follows publish fun _ hj => Bool.noConfusion hj

/-- Glued asynchronously, the consumers leave the owner free: the order can always
end paid or cancelled, from every state of the whole map. -/
theorem asyncBranches_done (x : asyncBranches.space.S) :
    (Formula.along (asyncBranches.proj none) ownerDone).holds x = true := by
  rw [Formula.holds_along asyncBranches_owner_follows]
  exact orders_done _

end DDD.Examples.WholeMap
