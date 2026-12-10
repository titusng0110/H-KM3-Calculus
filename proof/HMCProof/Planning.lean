import HMCProof.Actions

namespace HMC

structure SourcedRule where
  id : RuleId
  sourcePriority : Priority
  rule : Rule
  deriving Repr, DecidableEq

def outranks (higher lower : SourcedRule) : Bool :=
  decide (higher.sourcePriority > lower.sourcePriority ∨
    (higher.sourcePriority = lower.sourcePriority ∧ higher.rule.rulePriority > lower.rule.rulePriority))

def sources (context : Context) : List SourcedRule :=
  context.jurisdictionRegistry.ordered.flatMap fun (_, authority) =>
    (sortDistinct authority.rules).map fun rule =>
      ⟨(authority.jurisdictionId, rule.rulePriority), authority.jurisdictionPriority, rule⟩

def SourcedRule.declaredComponents (source : SourcedRule) : List JuralRelation :=
  match source.rule.conclusion with
  | .rel relation => relationComponents relation
  | .act _ => []

def SourcedRule.requiredAtoms (source : SourcedRule) : List Action :=
  (conditionReferences source.rule.condition).filterMap fun
    | .inl action => some action
    | .inr _ => none

def SourcedRule.requiredRelations (source : SourcedRule) : List JuralRelation :=
  (conditionReferences source.rule.condition).filterMap fun
    | .inl _ => none
    | .inr relation => some relation

def actionProducers (allRules : List SourcedRule) (action : Action) : List SourcedRule :=
  allRules.filter fun source => decide (source.rule.conclusion = .act action)

def relationProducers (allRules : List SourcedRule) (position : JuralRelation) : List SourcedRule :=
  allRules.filter fun source => source.declaredComponents.contains position

def incompatibilities (position : JuralRelation) : List (List JuralRelation) :=
  let asDual := fun kind => { position with relationType := kind, action := dual position.action }
  let swapParties := fun kind =>
    { position with relationType := kind, holder := position.counterparty, counterparty := position.holder }
  let opposite := fun relation => sortDistinct (position :: relationComponents relation)
  match position.relationType with
  | .duty => [opposite (asDual .duty), opposite (asDual .privilege)]
  | .privilege => [opposite (asDual .duty)]
  | .power => [opposite (swapParties .immunity)]
  | .immunity => [opposite (swapParties .power)]

def conflictGroups (allRules : List SourcedRule) : List (List JuralRelation) :=
  sortDistinct (allRules.flatMap fun source => source.declaredComponents.flatMap incompatibilities)

abbrev Defeat := Table JuralRelation (List RuleId)

structure PlannedRule where
  source : SourcedRule
  defeats : List Defeat
  deriving Repr, DecidableEq

def possibleDefeat (allRules : List SourcedRule) (source : SourcedRule)
    (conflict : List JuralRelation) : Option Defeat :=
  let owned := conflict.filter source.declaredComponents.contains
  if owned.isEmpty then none else
    let higher := conflict.map fun member =>
      (member, if owned = [member] then [] else
        ((relationProducers allRules member).filter fun candidate => outranks candidate source).map (·.id))
    if higher.all (fun (member, providers) => owned.contains member || !providers.isEmpty) then
      some higher
    else none

def availableFacts (context : Context) (allRules : List SourcedRule) : List Action :=
  sortDistinct (context.observations.ordered.map Prod.fst ++ allRules.filterMap fun source =>
    match source.rule.conclusion with
    | .act action => some action
    | .rel _ => none)

def availableInputs (facts : List Action) : Action → List Action
  | atom@(.atom name actor grounding) =>
    if actor = anyone then
      facts.filter fun
        | .atom otherName _ otherGrounding => decide (name = otherName ∧ grounding = otherGrounding)
        | _ => false
    else if facts.contains atom then [atom] else []
  | _ => []

def matchesActor : Action → Action → Bool
  | .atom _ actor _, .atom _ actual _ => decide (actual ≠ anyone) && matchesAgent actor actual
  | _, _ => false

abbrev Graph := Table RuleId (List RuleId)

def prerequisiteIds (allRules : List SourcedRule) (inputs : Table Action (List Action))
    (planned : PlannedRule) : List RuleId :=
  let factSources := planned.source.requiredAtoms.flatMap fun pattern =>
    (inputs.lookup pattern).getD [] |>.flatMap fun matched => (actionProducers allRules matched).map (·.id)
  let relationSources := planned.source.requiredRelations.flatMap fun relation =>
    (relationComponents relation).flatMap fun position => (relationProducers allRules position).map (·.id)
  let defeatSources := planned.defeats.flatMap fun conflict => conflict.flatMap Prod.snd
  sortDistinct (factSources ++ relationSources ++ defeatSources)

/-- Search only inside the unprocessed graph. One visit per vertex suffices
    to bound the length of any simple cycle, including a self edge. -/
def reaches (graph : Graph) (target : RuleId) : Nat → List RuleId → Bool
  | 0, _ => false
  | fuel + 1, frontier =>
    frontier.contains target ||
      reaches graph target fuel (sortDistinct (frontier.flatMap fun id => (graph.lookup id).getD []))

def cycleMembers (remaining : Graph) : List RuleId :=
  let ids := remaining.map Prod.fst
  let internal := remaining.map fun (id, deps) => (id, deps.filter ids.contains)
  ids.filter fun id => reaches internal id ids.length ((internal.lookup id).getD [])

def ready (remaining : Graph) (entry : RuleId × List RuleId) : Bool :=
  entry.2.all fun prerequisite => !(remaining.map Prod.fst).contains prerequisite

/-- Kahn's algorithm scans the ordered remaining keys for the least ready rule.
    Fuel counts removals, so validation terminates even on invalid graphs. -/
def kahn : Nat → Graph → Except ValidationError (List RuleId)
  | 0, [] => .ok []
  | 0, remaining => .error (.cyclicDependencies (cycleMembers remaining))
  | _ + 1, [] => .ok []
  | fuel + 1, remaining =>
    match remaining.find? (ready remaining) with
    | none => .error (.cyclicDependencies (cycleMembers remaining))
    | some (id, _) => do
      let tail ← kahn fuel (remaining.filter fun entry => decide (entry.1 ≠ id))
      pure (id :: tail)

def dependencyOrder (graph : Graph) : Except ValidationError (List RuleId) :=
  let ordered := graph.ordered
  kahn ordered.length ordered

end HMC
