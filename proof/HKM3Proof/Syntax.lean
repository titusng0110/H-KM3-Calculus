import Std

/-! The public vocabulary and immutable snapshot correspond to frontend/src/HKM3.hs. -/
namespace HKM3

-- A reducible bottom-up merge sort. The supplied fuel is bounded by the
-- finite input length; the fallback branches are unreachable for sortBy.
private def mergeSortedBy (comesFirst : α → α → Bool) : Nat → List α → List α → List α
  | _, [], right => right
  | _, left, [] => left
  | 0, left, right => left ++ right
  | fuel + 1, left@(first :: restLeft), right@(second :: restRight) =>
    if comesFirst first second then first :: mergeSortedBy comesFirst fuel restLeft right
    else second :: mergeSortedBy comesFirst fuel left restRight

private def mergePass (comesFirst : α → α → Bool) : List (List α) → List (List α)
  | [] => []
  | [run] => [run]
  | first :: second :: rest =>
    mergeSortedBy comesFirst (first.length + second.length) first second :: mergePass comesFirst rest

private def mergePasses (comesFirst : α → α → Bool) : Nat → List (List α) → List α
  | _, [] => []
  | _, [run] => run
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergePasses comesFirst fuel (mergePass comesFirst runs)

def sortBy (comesFirst : α → α → Bool) (values : List α) : List α :=
  mergePasses comesFirst values.length (values.map (fun value => [value]))

abbrev Agent := String
abbrev Priority := Int
abbrev JurisdictionId := String

inductive Action where
  | atom (name : String) (actor : Option Agent)
  | joint (left right : Action)
  | elective (left right : Action)
  | negate (action : Action)
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq

/-- The constructor and field order agrees with the Haskell `Ord Action`.
    It is written as a reducible function so kernel proofs can evaluate it. -/
def compareAction : Action → Action → Ordering
  | .atom firstName firstActor, .atom secondName secondActor =>
    (compare firstName secondName).then (compare firstActor secondActor)
  | .atom _ _, _ => .lt
  | _, .atom _ _ => .gt
  | .joint firstLeft firstRight, .joint secondLeft secondRight =>
    (compareAction firstLeft secondLeft).then (compareAction firstRight secondRight)
  | .joint _ _, _ => .lt
  | _, .joint _ _ => .gt
  | .elective firstLeft firstRight, .elective secondLeft secondRight =>
    (compareAction firstLeft secondLeft).then (compareAction firstRight secondRight)
  | .elective _ _, _ => .lt
  | _, .elective _ _ => .gt
  | .negate firstAction, .negate secondAction => compareAction firstAction secondAction

instance : Ord Action where
  compare := compareAction

inductive HohfeldianType where
  | duty | privilege | power | immunity
  deriving Repr, BEq, DecidableEq, Ord

structure JuralRelation where
  relationType : HohfeldianType
  action : Action
  holder : Agent
  counterparty : Agent
  jurisdiction : JurisdictionId
  deriving Repr, BEq, DecidableEq, Ord

inductive Element where
  | always | never
  | requireAction (action : Action)
  | requireRelation (relation : JuralRelation)
  | andK (left right : Element)
  | orK (left right : Element)
  | notM3 (element : Element)
  deriving Repr, BEq, DecidableEq, Ord

structure Rule where
  rulePriority : Priority
  condition : Element
  conclusion : JuralRelation
  deriving Repr, BEq, DecidableEq

/-- Lexicographic rule ordering, matching the Haskell record-field order. -/
def compareRule (first second : Rule) : Ordering :=
  (compare first.rulePriority second.rulePriority).then
    ((compare first.condition second.condition).then (compare first.conclusion second.conclusion))

instance : Ord Rule where
  compare := compareRule

/-- A finite set, ordered and deduplicated by the same record fields as Haskell. -/
abbrev RuleSet := Std.TreeSet Rule

def ruleSet (rules : List Rule) : RuleSet := Std.TreeSet.ofList rules

structure Jurisdiction where
  jurisdictionId : JurisdictionId
  jurisdictionPriority : Priority
  rules : RuleSet

structure Context where
  jurisdictions : Std.TreeMap JurisdictionId Jurisdiction := {}
  observations : Std.TreeMap Action Bool := {}

def emptyContext : Context := {}

def addJurisdiction (authority : Jurisdiction) (context : Context) : Context :=
  { context with jurisdictions := context.jurisdictions.insert authority.jurisdictionId authority }

inductive ObservationError where
  | nonAtomicObservation (action : Action)
  deriving Repr, BEq, DecidableEq

def observe (action : Action) (occurred : Bool) (context : Context) : Except ObservationError Context :=
  match action with
  | .atom _ _ => .ok { context with observations := context.observations.insert action occurred }
  | _ => .error (.nonAtomicObservation action)

end HKM3
