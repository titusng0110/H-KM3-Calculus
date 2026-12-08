import HKM3Proof.Index

namespace HKM3

inductive ValidationError where
  | duplicatePriority (jurisdiction : JurisdictionId) (priority : Priority)
  | duplicateJurisdictionPriority (priority : Priority)
  | unknownJurisdiction (jurisdiction : JurisdictionId)
  | cyclicDependencies (rules : List RuleId)
  | missingObservations (actions : List Action)
  | inconsistentDuties (duty opposite : JuralRelation)
  /-- A checked internal error; it is never silently treated as a false relation. -/
  | unavailableDependency (rule : RuleId) (action : Action)
  deriving Repr, BEq, DecidableEq

private def firstDuplicate [BEq α] : List α → Option α
  | [] | [_] => none
  | first :: second :: rest =>
      if first == second then some first else firstDuplicate (second :: rest)

private def sortedPriorities (priorities : List Priority) : List Priority :=
  sortBy (fun first second => decide (first ≤ second)) priorities

def validatePriorities (context : Context) : Except ValidationError Unit := do
  let jurisdictions := context.jurisdictions.toList.map Prod.snd
  match firstDuplicate (sortedPriorities (jurisdictions.map (·.jurisdictionPriority))) with
  | some duplicate => throw (.duplicateJurisdictionPriority duplicate)
  | none => pure ()
  for authority in jurisdictions do
    let priorities := authority.rules.toList.map (·.rulePriority)
    match firstDuplicate (sortedPriorities priorities) with
    | some duplicate => throw (.duplicatePriority authority.jurisdictionId duplicate)
    | none => pure ()

def validateRuleJurisdictions (context : Context) (index : RuleIndex) : Except ValidationError Unit := do
  for rule in index.indexedAuthorities do
    let definition := rule.indexedRule
    for relation in definition.conclusion :: referencedRelations definition.condition do
      if !context.jurisdictions.contains relation.jurisdiction then
        throw (.unknownJurisdiction relation.jurisdiction)

def validateObservations (context : Context) (actions : List Action) : Except ValidationError Unit := do
  let missing := (Std.TreeSet.ofList (actions.filter fun action => !context.observations.contains action)).toList
  if !missing.isEmpty then throw (.missingObservations missing)

def requiredObservations (index : RuleIndex) : List Action :=
  index.indexedAuthorities.flatMap fun rule => conditionAtoms rule.indexedRule.condition

abbrev DependencyGraph := Std.TreeMap RuleId (List RuleId)

def buildDependencyGraph (index : RuleIndex) : DependencyGraph := Id.run do
  let mut graph : DependencyGraph := {}
  for rule in index.indexedAuthorities do
    graph := graph.insert rule.ruleId (dependencyTargets index rule)
  return graph

private def transposeGraph (graph : DependencyGraph) (vertices : List RuleId) : DependencyGraph :=
  vertices.foldl (fun reversed source =>
    ((graph.get? source).getD []).foldl (fun result target =>
      result.insert target (source :: (result.get? target).getD [])) reversed) {}

-- Prepending a vertex after its descendants yields reverse finishing order.
private def depthFirstFinish (graph : DependencyGraph) : Nat → RuleId → Std.TreeSet RuleId → List RuleId → Std.TreeSet RuleId × List RuleId
  | 0, _, visited, order => (visited, order)
  | fuel + 1, vertex, visited, order =>
    if visited.contains vertex then (visited, order) else
    let initial := (visited.insert vertex, order)
    let (visited', order') := ((graph.get? vertex).getD []).foldl
      (fun (seen, finished) next => depthFirstFinish graph fuel next seen finished) initial
    (visited', vertex :: order')

private def depthFirstComponent (graph : DependencyGraph) : Nat → RuleId → Std.TreeSet RuleId → Std.TreeSet RuleId × List RuleId
  | 0, _, visited => (visited, [])
  | fuel + 1, vertex, visited =>
    if visited.contains vertex then (visited, []) else
    let initial := (visited.insert vertex, [vertex])
    ((graph.get? vertex).getD []).foldl (fun (seen, members) next =>
      let (seen', descendants) := depthFirstComponent graph fuel next seen
      (seen', members ++ descendants)) initial

/-- Return the first cyclic SCC in the same graph traversal order as the frontend. -/
def cyclicComponent (graph : DependencyGraph) (vertices : List RuleId) : Option (List RuleId) := Id.run do
  let fuel := vertices.length + 1
  let transpose := transposeGraph graph vertices
  let (_, order) := vertices.foldl (fun (visited, finished) vertex =>
    depthFirstFinish transpose fuel vertex visited finished) ({}, [])
  let mut visited : Std.TreeSet RuleId := {}
  for vertex in order do
    if !visited.contains vertex then
      let (seen, component) := depthFirstComponent graph fuel vertex visited
      visited := seen
      if component.length > 1 || ((graph.get? vertex).getD []).contains vertex then
        return some component
  return none

private def topologicalAux (graph : DependencyGraph) : Nat → List IndexedRule → List RuleId → List IndexedRule → Except ValidationError (List IndexedRule)
  | _, [], _, ordered => .ok ordered.reverse
  | 0, remaining, _, _ => .error (.cyclicDependencies (remaining.map (·.ruleId)))
  | fuel + 1, remaining, completed, ordered =>
    match remaining.find? (fun rule => ((graph.get? rule.ruleId).getD []).all completed.contains) with
    | some ready => topologicalAux graph fuel (remaining.filter fun rule => rule.ruleId != ready.ruleId)
        (ready.ruleId :: completed) (ready :: ordered)
    | none =>
      let ids := remaining.map (·.ruleId)
      let vertices := graph.toList.map Prod.fst
      .error (.cyclicDependencies ((cyclicComponent graph vertices).getD ids))

def topologicalRules (index : RuleIndex) : Except ValidationError (List IndexedRule) :=
  topologicalAux (buildDependencyGraph index) (index.indexedAuthorities.length + 1) index.indexedAuthorities [] []

def validateStructure (context : Context) (index : RuleIndex) : Except ValidationError (List IndexedRule) := do
  validatePriorities context
  validateRuleJurisdictions context index
  let ordered ← topologicalRules index
  validateObservations context (requiredObservations index)
  pure ordered

end HKM3
