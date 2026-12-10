import HMCProof.Syntax

namespace HMC

def jointParts : Action → List Action
  | .joint left right => jointParts left ++ jointParts right
  | action => [action]

def electiveParts : Action → List Action
  | .elective left right => electiveParts left ++ electiveParts right
  | action => [action]

private def rebuild (constructor : Action → Action → Action) (fallback : Action) :
    List Action → Action
  | [] => fallback
  | [single] => single
  | first :: second :: rest => constructor first (rebuild constructor fallback (second :: rest))

def combineActions (constructor : Action → Action → Action)
    (parts : Action → List Action) (left right : Action) : Action :=
  rebuild constructor left (sortDistinct (parts left ++ parts right))

def dual : Action → Action
  | a@(.atom ..) => .negate a
  | .negate action => action
  | .joint left right => combineActions .elective electiveParts (dual left) (dual right)
  | .elective left right => combineActions .joint jointParts (dual left) (dual right)

def normalizeAction : Action → Action
  | a@(.atom ..) => a
  | .negate action => dual (normalizeAction action)
  | .joint left right => combineActions .joint jointParts (normalizeAction left) (normalizeAction right)
  | .elective left right =>
      combineActions .elective electiveParts (normalizeAction left) (normalizeAction right)

def equivalentAction (a b : Action) : Bool := decide (normalizeAction a = normalizeAction b)

def normalizeRelation (relation : JuralRelation) : JuralRelation :=
  { relation with action := normalizeAction relation.action }

def relationComponents (relation : JuralRelation) : List JuralRelation :=
  let canonical := normalizeRelation relation
  match canonical.relationType with
  | .duty | .power => (jointParts canonical.action).map fun part => { canonical with action := part }
  | .privilege | .immunity => [canonical]

def atoms : Action → List Action
  | a@(.atom ..) => [a]
  | .negate action => atoms action
  | .joint left right | .elective left right => atoms left ++ atoms right

def conditionReferences : Element → List (Action ⊕ JuralRelation)
  | .always | .never => []
  | .requireAction action => (atoms action).map .inl
  | .requireRelation relation => [.inr relation]
  | .and left right | .or left right => conditionReferences left ++ conditionReferences right
  | .not condition => conditionReferences condition

def actionOccurred (atomOccurred : Action → Bool) : Action → Bool
  | a@(.atom ..) => atomOccurred a
  | .joint left right => actionOccurred atomOccurred left && actionOccurred atomOccurred right
  | .elective left right => actionOccurred atomOccurred left || actionOccurred atomOccurred right
  | .negate action => !actionOccurred atomOccurred action

end HMC
