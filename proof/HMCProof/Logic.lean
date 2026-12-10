import HMCProof.Syntax

namespace HMC

/-- Conjunction of severable components. -/
def andTDNU : TDNU → TDNU → TDNU
  | .u, _ | _, .u => .u
  | .n, _ | _, .n => .n
  | .d, _ | _, .d => .d
  | .t, .t => .t

/-- Independent rule support for the same component. -/
def combineSupportStatuses : TDNU → TDNU → TDNU
  | .t, _ | _, .t => .t
  | .d, _ | _, .d => .d
  | .n, _ | _, .n => .n
  | .u, .u => .u

theorem andTDNU_comm (x y : TDNU) : andTDNU x y = andTDNU y x := by
  cases x <;> cases y <;> rfl

theorem andTDNU_assoc (x y z : TDNU) :
    andTDNU (andTDNU x y) z = andTDNU x (andTDNU y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem andTDNU_idempotent (x : TDNU) : andTDNU x x = x := by cases x <;> rfl

theorem support_comm (x y : TDNU) :
    combineSupportStatuses x y = combineSupportStatuses y x := by
  cases x <;> cases y <;> rfl

theorem support_assoc (x y z : TDNU) :
    combineSupportStatuses (combineSupportStatuses x y) z =
      combineSupportStatuses x (combineSupportStatuses y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem support_idempotent (x : TDNU) : combineSupportStatuses x x = x := by
  cases x <;> rfl

@[simp] theorem support_undefined_left (x : TDNU) : combineSupportStatuses .u x = x := by
  cases x <;> rfl

@[simp] theorem support_undefined_right (x : TDNU) : combineSupportStatuses x .u = x := by
  cases x <;> rfl

theorem conjunction_true_iff (x y : TDNU) :
    andTDNU x y = .t ↔ x = .t ∧ y = .t := by
  cases x <;> cases y <;> simp [andTDNU]

theorem support_true_iff (x y : TDNU) :
    combineSupportStatuses x y = .t ↔ x = .t ∨ y = .t := by
  cases x <;> cases y <;> simp [combineSupportStatuses]

theorem support_undefined_iff (x y : TDNU) :
    combineSupportStatuses x y = .u ↔ x = .u ∧ y = .u := by
  cases x <;> cases y <;> simp [combineSupportStatuses]

theorem false_condition_never_effective (triggered defeated : Bool)
    (notTriggered : triggered = false) :
    (if !triggered then TDNU.n else if defeated then .d else .t) = .n := by
  simp [notTriggered]

end HMC
