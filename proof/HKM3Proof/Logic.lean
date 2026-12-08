import HKM3Proof.Syntax

namespace HKM3

inductive M3 where
  | t | f | u
  deriving Repr, BEq, DecidableEq

def notM3 : M3 → M3
  | .t => .f
  | .f => .t
  | .u => .u

def andK : M3 → M3 → M3
  | .f, _ => .f
  | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

def orK : M3 → M3 → M3
  | .t, _ => .t
  | _, .t => .t
  | .f, .f => .f
  | _, _ => .u

def condM3 : M3 → M3 → M3 → M3
  | .t, whenTrue, _ => whenTrue
  | .f, _, whenFalse => whenFalse
  | .u, _, _ => .u

theorem notM3_involution (x : M3) : notM3 (notM3 x) = x := by cases x <;> rfl

theorem andK_comm (x y : M3) : andK x y = andK y x := by cases x <;> cases y <;> rfl

theorem orK_comm (x y : M3) : orK x y = orK y x := by cases x <;> cases y <;> rfl

theorem andK_assoc (x y z : M3) : andK (andK x y) z = andK x (andK y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem orK_assoc (x y z : M3) : orK (orK x y) z = orK x (orK y z) := by
  cases x <;> cases y <;> cases z <;> rfl

theorem deMorgan_and (x y : M3) : notM3 (andK x y) = orK (notM3 x) (notM3 y) := by
  cases x <;> cases y <;> rfl

theorem deMorgan_or (x y : M3) : notM3 (orK x y) = andK (notM3 x) (notM3 y) := by
  cases x <;> cases y <;> rfl

theorem condM3_abstains (whenTrue whenFalse : M3) : condM3 .u whenTrue whenFalse = .u := rfl

end HKM3
