import HKM3Proof.Validation

namespace HKM3

abbrev EffectCache := Std.TreeMap (RuleId × Action) Bool

def cachedEffect (cache : EffectCache) (rule : IndexedRule) (action : Action) : Except ValidationError Bool :=
  match cache.get? (rule.ruleId, action) with
  | some value => .ok value
  | none => .error (.unavailableDependency rule.ruleId action)

def matchingRules (index : RuleIndex) (requested : RelationKey) : List IndexedRule :=
  sortBy higher ((rulesInBucket index (partyBucket requested)).filter fun rule =>
    positionCoversRelation requested (rulePosition rule))

def firstEffective (cache : EffectCache) (action : Action) : List IndexedRule → Except ValidationError (Option IndexedRule)
  | [] => .ok none
  | rule :: rest => do
    if ← cachedEffect cache rule action then return some rule
    firstEffective cache action rest

private def directValue (index : RuleIndex) (cache : EffectCache) (requested : RelationKey) : Except ValidationError M3 := do
  match ← firstEffective cache requested.relationAction (matchingRules index requested) with
  | some rule => pure (if (rulePosition rule).isAffirmative then .t else .f)
  | none => pure .u

def detachedValue (index : RuleIndex) (cache : EffectCache) (requested : RelationKey) : Except ValidationError M3 := do
  let matching ← firstEffective cache requested.relationAction (matchingRules index requested)
  match matching with
  | some rule => pure (if (rulePosition rule).isAffirmative then .t else .f)
  | none =>
    match requested.relationAction with
    | .joint _ _ =>
      (jointComponents requested.relationAction).foldlM (fun result component => do
        let value ← directValue index cache { requested with relationAction := component }
        pure (andK result value)) .t
    | _ => pure .u

def relationHolds (index : RuleIndex) (cache : EffectCache) (relation : JuralRelation) : Except ValidationError Bool := do
  let position := normalizeRelation relation
  let value ← detachedValue index cache position.positionRelation
  pure (value == (if position.isAffirmative then M3.t else M3.f))

def actionOccurred (context : Context) : Action → Except ValidationError Bool
  | action@(.atom _ _) =>
    match context.observations.get? action with
    | some value => .ok value
    | none => .error (.missingObservations [action])
  | .joint left right => do
    let leftValue ← actionOccurred context left
    if leftValue then actionOccurred context right else pure false
  | .elective left right => do
    let leftValue ← actionOccurred context left
    if leftValue then pure true else actionOccurred context right
  | .negate action => do pure (!(← actionOccurred context action))

def evaluateCondition (context : Context) (index : RuleIndex) (cache : EffectCache) : Element → Except ValidationError M3
  | .always => .ok .t
  | .never => .ok .f
  | .requireAction action => do pure (if ← actionOccurred context action then .t else .f)
  | .requireRelation relation => do pure (if ← relationHolds index cache relation then .t else .f)
  | .andK left right => do
    let leftValue ← evaluateCondition context index cache left
    if leftValue == .f then pure .f else do
      let rightValue ← evaluateCondition context index cache right
      pure (andK leftValue rightValue)
  | .orK left right => do
    let leftValue ← evaluateCondition context index cache left
    if leftValue == .t then pure .t else do
      let rightValue ← evaluateCondition context index cache right
      pure (orK leftValue rightValue)
  | .notM3 element => do pure (notM3 (← evaluateCondition context index cache element))

def ruleEffectiveForAction (context : Context) (index : RuleIndex) (cache : EffectCache)
    (requested : Action) (rule : IndexedRule) : Except ValidationError Bool := do
  let current := rule.indexedRule
  if (← evaluateCondition context index cache current.condition) != .t then return false
  let higherRules := (rulesInBucket index (bucketForRule rule)).filter fun candidate => higher candidate rule
  let directDefeated ← higherRules.anyM fun candidate => do
    match conflictScope requested (rulePosition rule) (rulePosition candidate) with
    | none => pure false
    | some conflictAction => cachedEffect cache candidate conflictAction
  if directDefeated then return false
  let exclusionDefeated ← (jointExclusionComponents rule).anyM fun (excluded, components) => do
    if requested != excluded.relationAction || !allComponentsHavePotentialSupport excluded components higherRules then
      return false
    components.allM fun component =>
      higherRules.anyM fun candidate => do
        if ruleConcludesAffirmativeComponent excluded component candidate then
          cachedEffect cache candidate component
        else pure false
  if exclusionDefeated then return false
  let componentDefeated ← (potentialComponentDefeaters index rule requested).anyM fun (exclusionRule, exclusionAction, supporters) => do
    if !(← cachedEffect cache exclusionRule exclusionAction) then return false
    supporters.allM fun (otherComponent, supportingRules) =>
      supportingRules.anyM fun supportingRule => cachedEffect cache supportingRule otherComponent
  pure (!componentDefeated)

def buildEffectCache (context : Context) (index : RuleIndex) (ordered : List IndexedRule) : Except ValidationError EffectCache := do
  let mut cache : EffectCache := {}
  for rule in ordered do
    for action in coveredActions (rulePosition rule) do
      let value ← ruleEffectiveForAction context index cache action rule
      cache := cache.insert (rule.ruleId, action) value
  return cache

def dutyCandidates (index : RuleIndex) : List RelationKey :=
  let keys := index.indexedAuthorities.flatMap fun rule =>
    let position := rulePosition rule
    let key := position.positionRelation
    if position.isAffirmative && key.relationKind == .conduct then
      (coveredActions position).map fun action => { key with relationAction := action }
    else []
  (Std.TreeSet.ofList keys).toList

def oppositeDuty (key : RelationKey) : RelationKey :=
  { key with relationAction := negateAction key.relationAction }

def dutyRelationFromKey (key : RelationKey) : JuralRelation :=
  ⟨.duty, key.relationAction, key.actingParty, key.affectedParty, key.relationJurisdiction⟩

def validateDutyCandidates (index : RuleIndex) (cache : EffectCache) : List RelationKey → Except ValidationError Unit
  | [] => .ok ()
  | key :: rest => do
    let value ← detachedValue index cache key
    let oppositeValue ← detachedValue index cache (oppositeDuty key)
    if value == .t && oppositeValue == .t then
      throw (.inconsistentDuties (dutyRelationFromKey key) (dutyRelationFromKey (oppositeDuty key)))
    else
      validateDutyCandidates index cache rest

def validateConsistency (index : RuleIndex) (cache : EffectCache) : Except ValidationError Unit :=
  validateDutyCandidates index cache (dutyCandidates index)

def prepare (context : Context) : Except ValidationError (RuleIndex × EffectCache) := do
  let index := buildRuleIndex context
  let ordered ← validateStructure context index
  let cache ← buildEffectCache context index ordered
  validateConsistency index cache
  return (index, cache)

def validate (context : Context) : Except ValidationError Unit := do
  let _ ← prepare context
  pure ()

def query (context : Context) (relation : JuralRelation) : Except ValidationError Bool := do
  let (index, cache) ← prepare context
  if !context.jurisdictions.contains relation.jurisdiction then
    throw (.unknownJurisdiction relation.jurisdiction)
  relationHolds index cache relation

def evalElement (context : Context) (element : Element) : Except ValidationError M3 := do
  let (index, cache) ← prepare context
  for relation in referencedRelations element do
    if !context.jurisdictions.contains relation.jurisdiction then throw (.unknownJurisdiction relation.jurisdiction)
  validateObservations context (conditionAtoms element)
  evaluateCondition context index cache element

end HKM3
