import HKM3Proof.Logic

namespace HKM3

def jointComponents : Action → List Action
  | .joint left right => jointComponents left ++ jointComponents right
  | action => [action]

def electiveComponents : Action → List Action
  | .elective left right => electiveComponents left ++ electiveComponents right
  | action => [action]

private def assemble (constructor : Action → Action → Action) (fallback : Action) : List Action → Action
  | [] => fallback
  | [last] => last
  | first :: second :: rest => constructor first (assemble constructor fallback (second :: rest))

def combineActions (constructor : Action → Action → Action) (components : Action → List Action)
    (first second : Action) : Action :=
  assemble constructor first (Std.TreeSet.ofList (components first ++ components second)).toList

def combineJoint := combineActions Action.joint jointComponents
def combineElective := combineActions Action.elective electiveComponents

def negateAction : Action → Action
  | action@(.atom _ _) => .negate action
  | .negate action => action
  | .joint left right => combineElective (negateAction left) (negateAction right)
  | .elective left right => combineJoint (negateAction left) (negateAction right)

def normalizeAction : Action → Action
  | action@(.atom _ _) => action
  | .negate action => negateAction (normalizeAction action)
  | .joint left right => combineJoint (normalizeAction left) (normalizeAction right)
  | .elective left right => combineElective (normalizeAction left) (normalizeAction right)

def equivalentAction (first second : Action) : Bool := normalizeAction first == normalizeAction second

end HKM3
