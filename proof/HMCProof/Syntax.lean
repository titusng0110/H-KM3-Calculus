import Std

namespace HMC

abbrev Agent := String
abbrev JurisdictionId := String
abbrev Priority := Int
abbrev RuleId := JurisdictionId × Priority

instance : Ord RuleId where
  compare first second :=
    match compare first.1 second.1 with
    | .eq => compare first.2 second.2
    | order => order

def world : Agent := "World"
def anyone : Agent := "Anyone"

def matchesAgent (pattern actual : Agent) : Bool :=
  if pattern = anyone ∧ actual ≠ world then true else decide (pattern = actual)

inductive TDNU where
  | t | d | n | u
  deriving Repr, DecidableEq

inductive Action where
  | atom (name : String) (actor : Agent) (grounding : JurisdictionId)
  | joint (left right : Action)
  | elective (left right : Action)
  | negate (action : Action)
  deriving Repr, DecidableEq

private def nextOrder (first rest : Ordering) : Ordering :=
  if first = .eq then rest else first

private def actionTag : Action → Nat
  | .atom .. => 0
  | .joint .. => 1
  | .elective .. => 2
  | .negate .. => 3

/-- Explicit structural order, matching Haskell's constructor and field order. -/
def compareAction : Action → Action → Ordering
  | .atom n a j, .atom n' a' j' =>
    nextOrder (compare n n') (nextOrder (compare a a') (compare j j'))
  | .joint a b, .joint a' b' | .elective a b, .elective a' b' =>
    nextOrder (compareAction a a') (compareAction b b')
  | .negate a, .negate a' => compareAction a a'
  | a, b => compare (actionTag a) (actionTag b)

instance : Ord Action := ⟨compareAction⟩

inductive HohfeldianType where
  | duty | privilege | power | immunity
  deriving Repr, DecidableEq, Ord

structure JuralRelation where
  relationType : HohfeldianType
  action : Action
  holder : Agent
  counterparty : Agent
  jurisdiction : JurisdictionId
  deriving Repr, DecidableEq, Ord

inductive Element where
  | always | never
  | requireAction (action : Action)
  | requireRelation (relation : JuralRelation)
  | and (left right : Element)
  | or (left right : Element)
  | not (condition : Element)
  deriving Repr, DecidableEq

private def elementTag : Element → Nat
  | .always => 0
  | .never => 1
  | .requireAction .. => 2
  | .requireRelation .. => 3
  | .and .. => 4
  | .or .. => 5
  | .not .. => 6

def compareElement : Element → Element → Ordering
  | .always, .always | .never, .never => .eq
  | .requireAction a, .requireAction b => compare a b
  | .requireRelation a, .requireRelation b => compare a b
  | .and a b, .and a' b' | .or a b, .or a' b' =>
    nextOrder (compareElement a a') (compareElement b b')
  | .not a, .not b => compareElement a b
  | a, b => compare (elementTag a) (elementTag b)

instance : Ord Element := ⟨compareElement⟩

inductive Conclusion where
  | rel (relation : JuralRelation)
  | act (action : Action)
  deriving Repr, DecidableEq, Ord

structure Rule where
  rulePriority : Priority
  condition : Element
  conclusion : Conclusion
  deriving Repr, DecidableEq, Ord

structure Jurisdiction where
  jurisdictionId : JurisdictionId
  jurisdictionPriority : Priority
  rules : List Rule
  deriving Repr, DecidableEq

/-- Finite maps use the last input entry on duplicate keys. -/
abbrev Table (κ ν : Type) := List (κ × ν)

def Table.lookup [DecidableEq κ] (entries : Table κ ν) (key : κ) : Option ν :=
  match entries with
  | [] => none
  | (other, value) :: rest =>
      match lookup rest key with
      | some result => some result
      | none => if other = key then some value else none

def Table.put [DecidableEq κ] (entries : Table κ ν) (key : κ) (value : ν) : Table κ ν :=
  entries.filter (fun entry => decide (entry.1 ≠ key)) ++ [(key, value)]

def insertOrdered (before : α → α → Bool) (value : α) : List α → List α
  | [] => [value]
  | prior :: rest =>
    if before value prior then value :: prior :: rest
    else prior :: insertOrdered before value rest

def sortValues [Ord α] (values : List α) : List α :=
  values.foldr (insertOrdered (fun a b => compare a b != .gt)) []

def sortDistinct [Ord α] [DecidableEq α] (values : List α) : List α :=
  (sortValues values).eraseDups

def Table.ordered [Ord κ] [DecidableEq κ] (entries : Table κ ν) : Table κ ν :=
  let unique := entries.foldl (fun acc (key, value) => Table.put acc key value) []
  unique.foldr (insertOrdered (fun a b => compare a.1 b.1 != .gt)) []

structure Context where
  jurisdictionRegistry : Table JurisdictionId Jurisdiction
  observations : Table Action Bool
  deriving Repr, DecidableEq

abbrev LegalState := Table JuralRelation TDNU

inductive ValidationError where
  | unknownJurisdiction (jurisdiction : JurisdictionId)
  | nonConcreteRelationParty (relation : JuralRelation)
  | missingObservations (actions : List Action)
  | requiringUndefinedRelation (ruleId : RuleId) (relation : JuralRelation)
  | nonAtomicObservation (action : Action)
  | nonConcreteObservation (action : Action)
  | contentiousObservation (ruleId : RuleId) (action : Action)
  | duplicateJurisdictionPriority (priority : Priority)
  | duplicateRulePriority (jurisdiction : JurisdictionId) (priority : Priority)
  | cyclicDependencies (rules : List RuleId)
  | inconsistentDuties (ruleId : RuleId)
  | nonAtomicInstitutionalAction (ruleId : RuleId) (action : Action)
  | unauthorizedInstitutionalAction (ruleId : RuleId) (action : Action)
  | nonAtomicQuery (relation : JuralRelation)
  deriving Repr, DecidableEq

end HMC
