import HMCProof.Planning

namespace HMC

def requireJurisdiction (context : Context) (target : JurisdictionId) :
    Except ValidationError Unit :=
  match context.jurisdictionRegistry.lookup target with
  | some _ => .ok ()
  | none => .error (.unknownJurisdiction target)

def validateActionScope (context : Context) (action : Action) :
    Except ValidationError Unit := do
  for atom in atoms action do
    if let .atom _ _ grounding := atom then
      if grounding ≠ world then requireJurisdiction context grounding

def validateRelationScope (context : Context) (relation : JuralRelation) :
    Except ValidationError Unit := do
  requireJurisdiction context relation.jurisdiction
  validateActionScope context relation.action
  if relation.holder = anyone ∨ relation.counterparty = anyone then
    throw (.nonConcreteRelationParty relation)

def validateObservationShape : Action → Except ValidationError Unit
  | atom@(.atom _ actor _) =>
    if actor = anyone then .error (.nonConcreteObservation atom) else .ok ()
  | action => .error (.nonAtomicObservation action)

def observe (action : Action) (occurred : Bool) (context : Context) :
    Except ValidationError Context := do
  validateActionScope context action
  validateObservationShape action
  pure { context with observations := context.observations.put action occurred }

def validateRuleScope (context : Context) (source : SourcedRule) :
    Except ValidationError Unit := do
  match source.rule.conclusion with
  | .rel relation => validateRelationScope context relation
  | .act action => validateActionScope context action
  for action in source.requiredAtoms do
    validateActionScope context action
  for relation in source.requiredRelations do
    validateRelationScope context relation

def duplicatePriority : List Priority → Option Priority
  | first :: second :: rest =>
    if first = second then some first else duplicatePriority (second :: rest)
  | _ => none

def validateIntegrity (source : SourcedRule) : Except ValidationError Unit := do
  match source.rule.conclusion with
  | .rel relation =>
    if relation.relationType = .duty then
      let parts := source.declaredComponents
      if (parts.flatMap incompatibilities).any (fun conflict => conflict.all parts.contains) then
        throw (.inconsistentDuties source.id)
  | .act (.atom ..) => pure ()
  | .act action => throw (.nonAtomicInstitutionalAction source.id action)

def outsideAuthority (context : Context) (sourcePriority : Priority) (name : String) : Bool :=
  decide (name = world) ||
    ((context.jurisdictionRegistry.lookup name).any fun authority =>
      decide (authority.jurisdictionPriority > sourcePriority))

def validateAuthority (context : Context) (source : SourcedRule) :
    Except ValidationError Unit := do
  if let .act action@(.atom _ actor grounding) := source.rule.conclusion then
    if actor = anyone ∨ outsideAuthority context source.sourcePriority actor = true ∨
        outsideAuthority context source.sourcePriority grounding = true then
      throw (.unauthorizedInstitutionalAction source.id action)

structure EvaluationPlan where
  orderedRules : List PlannedRule
  matchingInputs : Table Action (List Action)
  deriving Repr, DecidableEq

def prepare (context : Context) : Except ValidationError EvaluationPlan := do
  let registry := context.jurisdictionRegistry.ordered
  let observed := context.observations.ordered
  let allRules := sources context
  -- A. Scope and references
  for (key, authority) in registry do
    if key ≠ authority.jurisdictionId then throw (.unknownJurisdiction authority.jurisdictionId)
  for source in allRules do
    validateRuleScope context source
  for (fact, _) in observed do
    validateActionScope context fact
  let facts := availableFacts context allRules
  let required := sortDistinct (allRules.flatMap SourcedRule.requiredAtoms)
  let candidates := required.map fun pattern => (pattern, availableInputs facts pattern)
  let missing := (candidates.filter fun (_, found) => found.isEmpty).map Prod.fst
  if !missing.isEmpty then throw (.missingObservations missing)
  for source in allRules do
    for relation in source.requiredRelations do
      if !(relationComponents relation).all (fun part => !(relationProducers allRules part).isEmpty) then
        throw (.requiringUndefinedRelation source.id relation)
  -- B. Observation boundary
  for (fact, _) in observed do
    validateObservationShape fact
  for source in allRules do
    if let .act action := source.rule.conclusion then
      if (observed.lookup action).isSome then throw (.contentiousObservation source.id action)
  -- C. Priorities and the extended graph
  if let some priority := duplicatePriority (sortValues (registry.map (·.2.jurisdictionPriority))) then
    throw (.duplicateJurisdictionPriority priority)
  for (_, authority) in registry do
    let priorities := (sortDistinct authority.rules).map Rule.rulePriority
    if let some priority := duplicatePriority (sortValues priorities) then
      throw (.duplicateRulePriority authority.jurisdictionId priority)
  let matchedInputs := candidates.map fun (pattern, inputs) => (pattern, inputs.filter (matchesActor pattern))
  let conflicts := conflictGroups allRules
  let plans : List PlannedRule := allRules.map fun source =>
    ⟨source, conflicts.filterMap (possibleDefeat allRules source)⟩
  let graph := plans.map fun planned => (planned.source.id, prerequisiteIds allRules matchedInputs planned)
  let order ← dependencyOrder graph
  -- D. Duty integrity and action shape
  for source in allRules do
    validateIntegrity source
  -- E. Institutional authority
  for source in allRules do
    validateAuthority context source
  let ordered := order.filterMap fun id => plans.find? (fun plan => decide (plan.source.id = id))
  pure ⟨ordered, matchedInputs⟩

def validate (context : Context) : Except ValidationError Unit :=
  (prepare context).map (fun _ => ())

end HMC
