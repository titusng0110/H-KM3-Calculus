import HKM3Proof.Proofs

/-! Derived Hohfeldian names and theorems about the current query model.
These definitions do not add constructors or state transitions to the frontend. -/
namespace HKM3

def dutyQuery (context : Context) (action : Action) (obligor obligee : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  query context ⟨.duty, action, obligor, obligee, jurisdiction⟩

def claimQuery (context : Context) (action : Action) (claimant obligor : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  dutyQuery context action obligor claimant jurisdiction

def privilegeQuery (context : Context) (action : Action) (holder counterparty : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  query context ⟨.privilege, action, holder, counterparty, jurisdiction⟩

def noRightQuery (context : Context) (action : Action) (holder privilegedParty : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  privilegeQuery context action privilegedParty holder jurisdiction

def powerQuery (context : Context) (action : Action) (holder affected : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  query context ⟨.power, action, holder, affected, jurisdiction⟩

def liabilityQuery (context : Context) (action : Action) (holder powerHolder : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  powerQuery context action powerHolder holder jurisdiction

def immunityQuery (context : Context) (action : Action) (holder disabledParty : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  query context ⟨.immunity, action, holder, disabledParty, jurisdiction⟩

def disabilityQuery (context : Context) (action : Action) (holder immuneParty : Agent)
    (jurisdiction : JurisdictionId) : Except ValidationError Bool :=
  immunityQuery context action immuneParty holder jurisdiction

/-- Correlatives are defined by reversing the public party order. -/
theorem claim_duty_correlative (context : Context) (action : Action) (claimant obligor : Agent)
    (jurisdiction : JurisdictionId) :
    claimQuery context action claimant obligor jurisdiction = dutyQuery context action obligor claimant jurisdiction := rfl

theorem noRight_privilege_correlative (context : Context) (action : Action) (holder privilegedParty : Agent)
    (jurisdiction : JurisdictionId) :
    noRightQuery context action holder privilegedParty jurisdiction = privilegeQuery context action privilegedParty holder jurisdiction := rfl

theorem liability_power_correlative (context : Context) (action : Action) (holder powerHolder : Agent)
    (jurisdiction : JurisdictionId) :
    liabilityQuery context action holder powerHolder jurisdiction = powerQuery context action powerHolder holder jurisdiction := rfl

theorem disability_immunity_correlative (context : Context) (action : Action) (holder immuneParty : Agent)
    (jurisdiction : JurisdictionId) :
    disabilityQuery context action holder immuneParty jurisdiction = immunityQuery context action immuneParty holder jurisdiction := rfl

/-- Two opposite Boolean projections of the same resolved core value cannot both be true. -/
theorem relationHolds_opposites_exclusive (index : RuleIndex) (cache : EffectCache)
    (first second : JuralRelation)
    (sameKey : (normalizeRelation first).positionRelation = (normalizeRelation second).positionRelation)
    (affirmative : (normalizeRelation first).isAffirmative = true)
    (negative : (normalizeRelation second).isAffirmative = false) :
    ¬ (relationHolds index cache first = .ok true ∧ relationHolds index cache second = .ok true) := by
  intro ⟨firstTrue, secondTrue⟩
  unfold relationHolds at firstTrue secondTrue
  dsimp only at firstTrue secondTrue
  rw [sameKey, affirmative] at firstTrue
  rw [negative] at secondTrue
  cases result : detachedValue index cache (normalizeRelation second).positionRelation with
  | error failure =>
    rw [result] at firstTrue
    contradiction
  | ok value =>
    rw [result] at firstTrue secondTrue
    cases value with
    | t =>
      change (Except.ok false : Except ValidationError Bool) = .ok true at secondTrue
      cases secondTrue
    | f =>
      change (Except.ok false : Except ValidationError Bool) = .ok true at firstTrue
      cases firstTrue
    | u =>
      change (Except.ok false : Except ValidationError Bool) = .ok true at firstTrue
      cases firstTrue

/-- Public queries preserve the disjointness of opposite projections, including errors. -/
theorem query_opposites_exclusive (context : Context) (first second : JuralRelation)
    (sameKey : (normalizeRelation first).positionRelation = (normalizeRelation second).positionRelation)
    (affirmative : (normalizeRelation first).isAffirmative = true)
    (negative : (normalizeRelation second).isAffirmative = false) :
    ¬ (query context first = .ok true ∧ query context second = .ok true) := by
  intro ⟨firstTrue, secondTrue⟩
  cases prepared : prepare context with
  | error failure =>
    unfold query at firstTrue
    rw [prepared] at firstTrue
    contradiction
  | ok value =>
    obtain ⟨index, cache⟩ := value
    have firstCore : relationHolds index cache first = .ok true := by
      unfold query at firstTrue
      rw [prepared] at firstTrue
      dsimp at firstTrue
      split at firstTrue
      · contradiction
      · exact firstTrue
    have secondCore : relationHolds index cache second = .ok true := by
      unfold query at secondTrue
      rw [prepared] at secondTrue
      dsimp at secondTrue
      split at secondTrue
      · contradiction
      · exact secondTrue
    exact relationHolds_opposites_exclusive index cache first second sameKey affirmative negative ⟨firstCore, secondCore⟩


/-- Relation normalization preserves the target jurisdiction. -/
theorem normalized_relation_jurisdiction (relation : JuralRelation) :
    (normalizeRelation relation).positionRelation.relationJurisdiction = relation.jurisdiction := by
  cases relation with
  | mk kind action holder other jurisdiction => cases kind <;> rfl

/-- A true negative projection forces the corresponding affirmative projection to false. -/
theorem relationHolds_negative_implies_positive_false (index : RuleIndex) (cache : EffectCache)
    (first second : JuralRelation)
    (sameKey : (normalizeRelation first).positionRelation = (normalizeRelation second).positionRelation)
    (affirmative : (normalizeRelation first).isAffirmative = true)
    (negative : (normalizeRelation second).isAffirmative = false)
    (negativeTrue : relationHolds index cache second = .ok true) :
    relationHolds index cache first = .ok false := by
  unfold relationHolds at negativeTrue ⊢
  dsimp only at negativeTrue ⊢
  rw [sameKey, affirmative]
  rw [negative] at negativeTrue
  cases result : detachedValue index cache (normalizeRelation second).positionRelation with
  | error failure =>
    rw [result] at negativeTrue
    contradiction
  | ok value =>
    rw [result] at negativeTrue
    cases value with
    | t =>
      change (Except.ok false : Except ValidationError Bool) = .ok true at negativeTrue
      cases negativeTrue
    | f => rfl
    | u =>
      change (Except.ok false : Except ValidationError Bool) = .ok true at negativeTrue
      cases negativeTrue

/-- The implication holds for public query results, without treating errors as false. -/
theorem query_negative_implies_positive_false (context : Context) (first second : JuralRelation)
    (sameKey : (normalizeRelation first).positionRelation = (normalizeRelation second).positionRelation)
    (affirmative : (normalizeRelation first).isAffirmative = true)
    (negative : (normalizeRelation second).isAffirmative = false)
    (negativeTrue : query context second = .ok true) : query context first = .ok false := by
  have sameJurisdiction : first.jurisdiction = second.jurisdiction := by
    have h := congrArg RelationKey.relationJurisdiction sameKey
    simpa only [normalized_relation_jurisdiction] using h
  cases prepared : prepare context with
  | error failure =>
    unfold query at negativeTrue
    rw [prepared] at negativeTrue
    contradiction
  | ok value =>
    obtain ⟨index, cache⟩ := value
    cases registered : context.jurisdictions.contains second.jurisdiction with
    | false =>
      unfold query at negativeTrue
      rw [prepared] at negativeTrue
      change (if !context.jurisdictions.contains second.jurisdiction then
        Except.error (.unknownJurisdiction second.jurisdiction) else relationHolds index cache second) = .ok true at negativeTrue
      rw [registered] at negativeTrue
      contradiction
    | true =>
      have secondCore : relationHolds index cache second = .ok true := by
        unfold query at negativeTrue
        rw [prepared] at negativeTrue
        change (if !context.jurisdictions.contains second.jurisdiction then
          Except.error (.unknownJurisdiction second.jurisdiction) else relationHolds index cache second) = .ok true at negativeTrue
        rw [registered] at negativeTrue
        exact negativeTrue
      have firstCore := relationHolds_negative_implies_positive_false index cache first second sameKey affirmative negative secondCore
      unfold query
      rw [prepared]
      change (if !context.jurisdictions.contains first.jurisdiction then
        Except.error (.unknownJurisdiction first.jurisdiction) else relationHolds index cache first) = .ok false
      rw [sameJurisdiction, registered]
      exact firstCore

/-- A power and the corresponding immunity cannot both be established. -/
theorem power_immunity_exclusive (context : Context) (action : Action) (powerHolder immuneHolder : Agent)
    (jurisdiction : JurisdictionId) :
    ¬ (powerQuery context action powerHolder immuneHolder jurisdiction = .ok true ∧
       immunityQuery context action immuneHolder powerHolder jurisdiction = .ok true) := by
  exact query_opposites_exclusive context
    ⟨.power, action, powerHolder, immuneHolder, jurisdiction⟩
    ⟨.immunity, action, immuneHolder, powerHolder, jurisdiction⟩ rfl rfl rfl

/-- A duty to refrain and the corresponding privilege to act cannot both be established. -/
theorem duty_to_refrain_privilege_exclusive (context : Context) (action : Action) (holder other : Agent)
    (jurisdiction : JurisdictionId) :
    ¬ (dutyQuery context (.negate action) holder other jurisdiction = .ok true ∧
       privilegeQuery context action holder other jurisdiction = .ok true) := by
  exact query_opposites_exclusive context
    ⟨.duty, .negate action, holder, other, jurisdiction⟩
    ⟨.privilege, action, holder, other, jurisdiction⟩ rfl rfl rfl

/-- An established immunity makes the corresponding power query false. -/
theorem immunity_excludes_power (context : Context) (action : Action) (powerHolder immuneHolder : Agent)
    (jurisdiction : JurisdictionId)
    (immunity : immunityQuery context action immuneHolder powerHolder jurisdiction = .ok true) :
    powerQuery context action powerHolder immuneHolder jurisdiction = .ok false := by
  exact query_negative_implies_positive_false context
    ⟨.power, action, powerHolder, immuneHolder, jurisdiction⟩
    ⟨.immunity, action, immuneHolder, powerHolder, jurisdiction⟩ rfl rfl rfl immunity

/-- An established privilege makes the corresponding duty to refrain false. -/
theorem privilege_excludes_duty_to_refrain (context : Context) (action : Action) (holder other : Agent)
    (jurisdiction : JurisdictionId)
    (privilege : privilegeQuery context action holder other jurisdiction = .ok true) :
    dutyQuery context (.negate action) holder other jurisdiction = .ok false := by
  exact query_negative_implies_positive_false context
    ⟨.duty, .negate action, holder, other, jurisdiction⟩
    ⟨.privilege, action, holder, other, jurisdiction⟩ rfl rfl rfl privilege

/-- A claim to performance and the actor's privilege to refrain are opposed. -/
theorem claim_to_refrain_and_privilege_to_act_exclusive (context : Context) (action : Action)
    (claimant obligor : Agent) (jurisdiction : JurisdictionId) :
    ¬ (claimQuery context (.negate action) claimant obligor jurisdiction = .ok true ∧
       privilegeQuery context action obligor claimant jurisdiction = .ok true) := by
  exact duty_to_refrain_privilege_exclusive context action obligor claimant jurisdiction

/-- Liability and the corresponding disability cannot both be established. -/
theorem liability_disability_exclusive (context : Context) (action : Action)
    (liableParty powerHolder : Agent) (jurisdiction : JurisdictionId) :
    ¬ (liabilityQuery context action liableParty powerHolder jurisdiction = .ok true ∧
       disabilityQuery context action powerHolder liableParty jurisdiction = .ok true) := by
  exact power_immunity_exclusive context action powerHolder liableParty jurisdiction

/-- Without any matching rule, a non-joint core position abstains. -/
theorem no_matching_nonjoint_detaches_unknown (index : RuleIndex) (cache : EffectCache)
    (key : RelationKey)
    (noMatch : matchingRules index key = [])
    (notJoint : ∀ left right, key.relationAction ≠ .joint left right) :
    detachedValue index cache key = .ok .u := by
  unfold detachedValue
  rw [noMatch]
  cases actionForm : key.relationAction with
  | atom name actor => rfl
  | negate inner => rfl
  | elective left right => rfl
  | joint left right => exact False.elim (notJoint left right actionForm)

/-- Abstention maps an affirmative public query to false. -/
theorem unmatched_affirmative_query_false (context : Context) (relation : JuralRelation)
    (index : RuleIndex) (cache : EffectCache)
    (prepared : prepare context = .ok (index, cache))
    (registered : context.jurisdictions.contains relation.jurisdiction = true)
    (affirmative : (normalizeRelation relation).isAffirmative = true)
    (noMatch : matchingRules index (normalizeRelation relation).positionRelation = [])
    (notJoint : ∀ left right, (normalizeRelation relation).positionRelation.relationAction ≠ .joint left right) :
    query context relation = .ok false := by
  have detached := no_matching_nonjoint_detaches_unknown index cache
    (normalizeRelation relation).positionRelation noMatch notJoint
  unfold query
  rw [prepared]
  change (if !context.jurisdictions.contains relation.jurisdiction then
    Except.error (.unknownJurisdiction relation.jurisdiction) else relationHolds index cache relation) = .ok false
  rw [registered]
  change relationHolds index cache relation = .ok false
  unfold relationHolds
  dsimp only
  rw [detached, affirmative]
  rfl

/-- Ross shield for duty: the separate elective action remains absent when it has no matching rule. -/
theorem ross_shield_duty (context : Context) (action alternative : Action) (holder other : Agent)
    (jurisdiction : JurisdictionId) (index : RuleIndex) (cache : EffectCache)
    (established : dutyQuery context action holder other jurisdiction = .ok true)
    (prepared : prepare context = .ok (index, cache))
    (registered : context.jurisdictions.contains jurisdiction = true)
    (noMatch : matchingRules index (normalizeRelation
      ⟨.duty, .elective action alternative, holder, other, jurisdiction⟩).positionRelation = [])
    (notJoint : ∀ left right, (normalizeRelation
      ⟨.duty, .elective action alternative, holder, other, jurisdiction⟩).positionRelation.relationAction ≠ .joint left right) :
    dutyQuery context action holder other jurisdiction = .ok true ∧
    dutyQuery context (.elective action alternative) holder other jurisdiction = .ok false := by
  refine ⟨established, ?_⟩
  exact unmatched_affirmative_query_false context
    ⟨.duty, .elective action alternative, holder, other, jurisdiction⟩ index cache prepared registered rfl noMatch notJoint

/-- The same action-algebra shield applies to power. -/
theorem ross_shield_power (context : Context) (action alternative : Action) (holder other : Agent)
    (jurisdiction : JurisdictionId) (index : RuleIndex) (cache : EffectCache)
    (established : powerQuery context action holder other jurisdiction = .ok true)
    (prepared : prepare context = .ok (index, cache))
    (registered : context.jurisdictions.contains jurisdiction = true)
    (noMatch : matchingRules index (normalizeRelation
      ⟨.power, .elective action alternative, holder, other, jurisdiction⟩).positionRelation = [])
    (notJoint : ∀ left right, (normalizeRelation
      ⟨.power, .elective action alternative, holder, other, jurisdiction⟩).positionRelation.relationAction ≠ .joint left right) :
    powerQuery context action holder other jurisdiction = .ok true ∧
    powerQuery context (.elective action alternative) holder other jurisdiction = .ok false := by
  refine ⟨established, ?_⟩
  exact unmatched_affirmative_query_false context
    ⟨.power, .elective action alternative, holder, other, jurisdiction⟩ index cache prepared registered rfl noMatch notJoint

/-- Each duty candidate accepted by the consistency scan excludes its dual. -/
theorem checked_duty_candidates_consistent (index : RuleIndex) (cache : EffectCache)
    (keys : List RelationKey) (key : RelationKey)
    (checked : validateDutyCandidates index cache keys = .ok ())
    (member : key ∈ keys) :
    ¬ (detachedValue index cache key = .ok .t ∧
       detachedValue index cache (oppositeDuty key) = .ok .t) := by
  induction keys with
  | nil => simp at member
  | cons head tail inductionHypothesis =>
    simp only [List.mem_cons] at member
    rcases member with same | inTail
    · subst head
      intro ⟨firstTrue, oppositeTrue⟩
      unfold validateDutyCandidates at checked
      rw [firstTrue, oppositeTrue] at checked
      contradiction
    · cases firstResult : detachedValue index cache head with
      | error failure =>
        unfold validateDutyCandidates at checked
        rw [firstResult] at checked
        contradiction
      | ok firstValue =>
        cases secondResult : detachedValue index cache (oppositeDuty head) with
        | error failure =>
          unfold validateDutyCandidates at checked
          rw [firstResult, secondResult] at checked
          contradiction
        | ok secondValue =>
          have tailChecked : validateDutyCandidates index cache tail = .ok () := by
            unfold validateDutyCandidates at checked
            rw [firstResult, secondResult] at checked
            cases firstValue <;> cases secondValue <;> first | exact checked | contradiction
          exact inductionHypothesis tailChecked inTail

/-- A successful consistency scan rules out both outcomes for every scanned candidate. -/
theorem axiomD_for_scanned_candidate (index : RuleIndex) (cache : EffectCache) (key : RelationKey)
    (checked : validateConsistency index cache = .ok ())
    (member : key ∈ dutyCandidates index) :
    ¬ (detachedValue index cache key = .ok .t ∧
       detachedValue index cache (oppositeDuty key) = .ok .t) := by
  exact checked_duty_candidates_consistent index cache (dutyCandidates index) key checked member


/-- Preparing a context successfully includes a successful consistency scan. -/
theorem prepared_consistency (context : Context) (index : RuleIndex) (cache : EffectCache)
    (prepared : prepare context = .ok (index, cache)) : validateConsistency index cache = .ok () := by
  unfold prepare at prepared
  dsimp only at prepared
  cases structural : validateStructure context (buildRuleIndex context) with
  | error failure =>
    rw [structural] at prepared
    contradiction
  | ok ordered =>
    rw [structural] at prepared
    change (do
      let actualCache ← buildEffectCache context (buildRuleIndex context) ordered
      validateConsistency (buildRuleIndex context) actualCache
      pure (buildRuleIndex context, actualCache)) = .ok (index, cache) at prepared
    cases cacheResult : buildEffectCache context (buildRuleIndex context) ordered with
    | error failure =>
      rw [cacheResult] at prepared
      contradiction
    | ok actualCache =>
      rw [cacheResult] at prepared
      change (do
        validateConsistency (buildRuleIndex context) actualCache
        pure (buildRuleIndex context, actualCache)) = .ok (index, cache) at prepared
      cases consistency : validateConsistency (buildRuleIndex context) actualCache with
      | error failure =>
        rw [consistency] at prepared
        contradiction
      | ok successValue =>
        rw [consistency] at prepared
        change Except.ok (buildRuleIndex context, actualCache) = .ok (index, cache) at prepared
        cases prepared
        exact consistency

/-- A successful true affirmative query came from a T-valued core position. -/
theorem affirmative_query_true_core (context : Context) (relation : JuralRelation)
    (index : RuleIndex) (cache : EffectCache)
    (prepared : prepare context = .ok (index, cache))
    (affirmative : (normalizeRelation relation).isAffirmative = true)
    (established : query context relation = .ok true) :
    detachedValue index cache (normalizeRelation relation).positionRelation = .ok .t := by
  have coreQuery : relationHolds index cache relation = .ok true := by
    unfold query at established
    rw [prepared] at established
    dsimp at established
    split at established
    · contradiction
    · exact established
  unfold relationHolds at coreQuery
  dsimp only at coreQuery
  rw [affirmative] at coreQuery
  cases result : detachedValue index cache (normalizeRelation relation).positionRelation with
  | error failure =>
    rw [result] at coreQuery
    contradiction
  | ok value =>
    cases value with
    | t => rfl
    | f =>
      rw [result] at coreQuery
      change (Except.ok false : Except ValidationError Bool) = .ok true at coreQuery
      cases coreQuery
    | u =>
      rw [result] at coreQuery
      change (Except.ok false : Except ValidationError Bool) = .ok true at coreQuery
      cases coreQuery

/-- Axiom D for a public duty whose normalized key belongs to the scanned candidate set. -/
theorem axiomD_for_scanned_public_duty (context : Context) (action : Action) (holder other : Agent)
    (jurisdiction : JurisdictionId) (index : RuleIndex) (cache : EffectCache)
    (prepared : prepare context = .ok (index, cache))
    (member : (normalizeRelation ⟨.duty, action, holder, other, jurisdiction⟩).positionRelation ∈ dutyCandidates index) :
    ¬ (dutyQuery context action holder other jurisdiction = .ok true ∧
       dutyQuery context (.negate action) holder other jurisdiction = .ok true) := by
  intro ⟨firstTrue, secondTrue⟩
  have firstCore := affirmative_query_true_core context
    ⟨.duty, action, holder, other, jurisdiction⟩ index cache prepared rfl firstTrue
  have secondCore := affirmative_query_true_core context
    ⟨.duty, .negate action, holder, other, jurisdiction⟩ index cache prepared rfl secondTrue
  apply axiomD_for_scanned_candidate index cache
    (normalizeRelation ⟨.duty, action, holder, other, jurisdiction⟩).positionRelation
    (prepared_consistency context index cache prepared) member
  constructor
  · exact firstCore
  · exact secondCore

/-- A matching position preserves kind, ordered parties, and target jurisdiction. -/
theorem matching_position_scope (requested : RelationKey) (position : NormativePosition)
    (matched : positionCoversRelation requested position = true) :
    requested.relationKind = position.positionRelation.relationKind ∧
    requested.actingParty = position.positionRelation.actingParty ∧
    requested.affectedParty = position.positionRelation.affectedParty ∧
    requested.relationJurisdiction = position.positionRelation.relationJurisdiction := by
  simp only [positionCoversRelation, Bool.and_eq_true, beq_iff_eq] at matched
  exact ⟨matched.1.1.1.1, matched.1.1.1.2, matched.1.1.2, matched.1.2⟩

/-- A rule cannot be its own higher-precedence direct defeater. -/
theorem no_direct_self_defeat (rule : IndexedRule) :
    (higher rule rule && rulesConflict rule.indexedRule rule.indexedRule) = false := by
  rw [precedence_irreflexive]
  rfl

/-- Lex superior: a higher source jurisdiction outranks any local rule priority. -/
theorem lex_superior (first second : IndexedRule)
    (rank : first.authorityPriority > second.authorityPriority) : higher first second = true := by
  simp [higher, rank]

/-- Lex specialis at equal source priority: the higher local rank prevails. -/
theorem lex_specialis (first second : IndexedRule)
    (sameAuthorityRank : first.authorityPriority = second.authorityPriority)
    (rank : first.ruleId.2 > second.ruleId.2) : higher first second = true := by
  simp [higher, sameAuthorityRank, rank]

/-- A guarded adapter for changing a state; this is not an implicit frontend transition. -/
def exercisePower {State : Type} (context : Context) (action : Action) (holder affected : Agent)
    (jurisdiction : JurisdictionId) (change : State → State) (before : State) : Except ValidationError State :=
  match powerQuery context action holder affected jurisdiction with
  | .error failure => .error failure
  | .ok false => .ok before
  | .ok true => .ok (change before)

/-- Hartian nullity for this explicit guard: an absent power leaves the state unchanged. -/
theorem hartian_nullity {State : Type} (context : Context) (action : Action) (holder affected : Agent)
    (jurisdiction : JurisdictionId) (change : State → State) (before : State)
    (absent : powerQuery context action holder affected jurisdiction = .ok false) :
    exercisePower context action holder affected jurisdiction change before = .ok before := by
  unfold exercisePower
  rw [absent]

/-- An evaluation error is preserved; it is not interpreted as absent power. -/
theorem exercisePower_preserves_error {State : Type} (context : Context) (action : Action) (holder affected : Agent)
    (jurisdiction : JurisdictionId) (change : State → State) (before : State) (failure : ValidationError)
    (errorResult : powerQuery context action holder affected jurisdiction = .error failure) :
    exercisePower context action holder affected jurisdiction change before = .error failure := by
  unfold exercisePower
  rw [errorResult]

end HKM3
