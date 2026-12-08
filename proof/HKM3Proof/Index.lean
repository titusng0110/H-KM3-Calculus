import HKM3Proof.Norms

namespace HKM3

abbrev PartyBucket := RelationKind × Agent × Agent × JurisdictionId
abbrev PrerequisiteKey := RelationKind × JurisdictionId × Action

structure RuleIndex where
  indexedAuthorities : List IndexedRule
  byPartyBucket : Std.TreeMap PartyBucket (List IndexedRule)
  byPrereqKey : Std.TreeMap PrerequisiteKey (List RuleId)

def partyBucket (relation : RelationKey) : PartyBucket :=
  (relation.relationKind, relation.actingParty, relation.affectedParty, relation.relationJurisdiction)

def bucketForRule (rule : IndexedRule) : PartyBucket := partyBucket (rulePosition rule).positionRelation

def rulesInBucket (index : RuleIndex) (bucket : PartyBucket) : List IndexedRule :=
  (index.byPartyBucket.get? bucket).getD []

def buildRuleIndex (context : Context) : RuleIndex := Id.run do
  let authorityRules := allRules context
  let mut partyBuckets : Std.TreeMap PartyBucket (List IndexedRule) := {}
  let mut prerequisiteKeys : Std.TreeMap PrerequisiteKey (List RuleId) := {}
  for rule in authorityRules.reverse do
    let bucket := bucketForRule rule
    partyBuckets := partyBuckets.insert bucket (rule :: (partyBuckets.get? bucket).getD [])
    let position := rulePosition rule
    let relation := position.positionRelation
    for coveredAction in coveredActions position do
      let key := (relation.relationKind, relation.relationJurisdiction, coveredAction)
      prerequisiteKeys := prerequisiteKeys.insert key (rule.ruleId :: (prerequisiteKeys.get? key).getD [])
  return ⟨authorityRules, partyBuckets, prerequisiteKeys⟩

def referencedRelations : Element → List JuralRelation
  | .requireRelation relation => [relation]
  | .andK left right | .orK left right => referencedRelations left ++ referencedRelations right
  | .notM3 element => referencedRelations element
  | _ => []

def atomicActions : Action → List Action
  | atomic@(.atom _ _) => [atomic]
  | .joint left right | .elective left right => atomicActions left ++ atomicActions right
  | .negate action => atomicActions action

def conditionAtoms : Element → List Action
  | .requireAction action => atomicActions action
  | .andK left right | .orK left right => conditionAtoms left ++ conditionAtoms right
  | .notM3 element => conditionAtoms element
  | _ => []

def possibleJointDefeaters (authorityRules : List IndexedRule) (exclusionRule : IndexedRule) : List RuleId :=
  let higherRules := authorityRules.filter fun rule => higher rule exclusionRule
  let ids := (jointExclusionComponents exclusionRule).flatMap fun (excluded, components) =>
    if allComponentsHavePotentialSupport excluded components higherRules then
      (higherRules.filter fun rule => components.any fun component => ruleConcludesAffirmativeComponent excluded component rule).map (·.ruleId)
    else []
  (Std.TreeSet.ofList ids).toList

abbrev ComponentDefeater := IndexedRule × Action × List (Action × List IndexedRule)

def potentialComponentDefeaters (index : RuleIndex) (dependent : IndexedRule) (requested : Action) : List ComponentDefeater :=
  if !(rulePosition dependent).isAffirmative then [] else
  let higherRules := (rulesInBucket index (bucketForRule dependent)).filter fun rule => higher rule dependent
  higherRules.flatMap fun exclusionRule =>
    (jointExclusionComponents exclusionRule).filterMap fun (excluded, components) =>
      let supporters := (components.filter (· != requested)).map fun other =>
        (other, higherRules.filter (ruleConcludesAffirmativeComponent excluded other))
      if components.contains requested && supporters.all (fun (_, rules) => !rules.isEmpty) then
        some (exclusionRule, excluded.relationAction, supporters)
      else none

def dependencyTargets (index : RuleIndex) (dependent : IndexedRule) : List RuleId :=
  let definition := dependent.indexedRule
  let required := (referencedRelations definition.condition).flatMap fun relation =>
    let requested := (normalizeRelation relation).positionRelation
    (queryActions requested.relationAction).flatMap fun action =>
      (index.byPrereqKey.get? (requested.relationKind, requested.relationJurisdiction, action)).getD []
  let bucket := rulesInBucket index (bucketForRule dependent)
  let conflicting := (bucket.filter fun candidate => higher candidate dependent && rulesConflict definition candidate.indexedRule).map (·.ruleId)
  let jointDefeaters := possibleJointDefeaters bucket dependent
  let componentDefeaters := if (rulePosition dependent).isAffirmative then
    (coveredActions (rulePosition dependent)).flatMap fun component =>
      (potentialComponentDefeaters index dependent component).flatMap fun (exclusion, _, supporters) =>
        exclusion.ruleId :: supporters.flatMap (fun (_, rules) => rules.map (·.ruleId))
    else []
  (Std.TreeSet.ofList (required ++ conflicting ++ jointDefeaters ++ componentDefeaters)).toList

end HKM3
