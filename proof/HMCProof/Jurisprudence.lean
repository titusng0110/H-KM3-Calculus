import HMCProof.Properties

namespace HMC

def claimQuery (context : Context) (action : Action) (claimant obligor : Agent)
    (target : JurisdictionId) : Except ValidationError TDNU :=
  query context ⟨.duty, action, obligor, claimant, target⟩

def noRightQuery (context : Context) (action : Action) (holder privileged : Agent)
    (target : JurisdictionId) : Except ValidationError TDNU :=
  query context ⟨.privilege, action, privileged, holder, target⟩

def liabilityQuery (context : Context) (action : Action) (holder empowered : Agent)
    (target : JurisdictionId) : Except ValidationError TDNU :=
  query context ⟨.power, action, empowered, holder, target⟩

def disabilityQuery (context : Context) (action : Action) (holder immune : Agent)
    (target : JurisdictionId) : Except ValidationError TDNU :=
  query context ⟨.immunity, action, immune, holder, target⟩

theorem claim_duty_correlative (context : Context) (action : Action) (claimant obligor : Agent)
    (target : JurisdictionId) :
    claimQuery context action claimant obligor target =
      query context ⟨.duty, action, obligor, claimant, target⟩ := rfl

theorem noRight_privilege_correlative (context : Context) (action : Action) (holder privileged : Agent)
    (target : JurisdictionId) :
    noRightQuery context action holder privileged target =
      query context ⟨.privilege, action, privileged, holder, target⟩ := rfl

theorem liability_power_correlative (context : Context) (action : Action) (holder empowered : Agent)
    (target : JurisdictionId) :
    liabilityQuery context action holder empowered target =
      query context ⟨.power, action, empowered, holder, target⟩ := rfl

theorem disability_immunity_correlative (context : Context) (action : Action) (holder immune : Agent)
    (target : JurisdictionId) :
    disabilityQuery context action holder immune target =
      query context ⟨.immunity, action, immune, holder, target⟩ := rfl

/-- Optional caller adapter. A power query itself is read-only. -/
def exercisePower {State : Type} (context : Context) (action : Action) (holder affected : Agent)
    (target : JurisdictionId) (change : State → State) (state : State) :
    Except ValidationError State := do
  let status ← query context ⟨.power, action, holder, affected, target⟩
  return if status = .t then change state else state

theorem hartian_nullity {State : Type} (context : Context) (action : Action)
    (holder affected : Agent) (target : JurisdictionId) (change : State → State) (state : State)
    (status : TDNU) (inactive : status ≠ .t)
    (answer : query context ⟨.power, action, holder, affected, target⟩ = .ok status) :
    exercisePower context action holder affected target change state = .ok state := by
  simp [exercisePower, answer, inactive, bind, Except.bind, pure, Except.pure]

theorem exercisePower_preserves_error {State : Type} (context : Context) (action : Action)
    (holder affected : Agent) (target : JurisdictionId) (change : State → State) (state : State)
    (diagnostic : ValidationError)
    (answer : query context ⟨.power, action, holder, affected, target⟩ = .error diagnostic) :
    exercisePower context action holder affected target change state = .error diagnostic := by
  simp [exercisePower, answer, bind, Except.bind]

theorem exercisePower_active_applies_change {State : Type} (context : Context) (action : Action)
    (holder affected : Agent) (target : JurisdictionId) (change : State → State) (state : State)
    (answer : query context ⟨.power, action, holder, affected, target⟩ = .ok .t) :
    exercisePower context action holder affected target change state = .ok (change state) := by
  simp [exercisePower, answer, bind, Except.bind, pure, Except.pure]

theorem no_direct_self_defeat (rules : List SourcedRule) (source : SourcedRule)
    (position : JuralRelation) :
    source ∉ (relationProducers rules position).filter (fun other => outranks other source) := by
  simp [precedence_irreflexive]

theorem component_defeater_has_higher_precedence {rules : List SourcedRule} {source other : SourcedRule}
    {position : JuralRelation}
    (possible : other ∈ (relationProducers rules position).filter (fun candidate => outranks candidate source)) :
    outranks other source = true ∧ position ∈ other.declaredComponents := by
  have producer := (List.mem_filter.mp possible).1
  exact ⟨(List.mem_filter.mp possible).2, List.contains_iff_mem.mp (List.mem_filter.mp producer).2⟩

private theorem mem_insertOrdered (before : α → α → Bool) (value x : α) (values : List α) :
    x ∈ insertOrdered before value values ↔ x = value ∨ x ∈ values := by
  induction values with
  | nil => simp [insertOrdered]
  | cons head rest ih =>
    by_cases order : before value head = true <;> simp [insertOrdered, order, ih, or_left_comm]

theorem mem_sortValues [Ord α] (x : α) (values : List α) :
    x ∈ sortValues values ↔ x ∈ values := by
  induction values with
  | nil => simp [sortValues]
  | cons head rest ih =>
    change x ∈ insertOrdered _ head (sortValues rest) ↔ x ∈ head :: rest
    simp [mem_insertOrdered, ih]

theorem mem_sortDistinct [Ord α] [DecidableEq α] (x : α) (values : List α) :
    x ∈ sortDistinct values ↔ x ∈ values := by
  rw [sortDistinct, List.mem_eraseDups, mem_sortValues]

theorem table_lookup_none_of_no_key [DecidableEq κ] (table : Table κ ν) (key : κ)
    (absent : ∀ entry ∈ table, entry.1 ≠ key) : table.lookup key = none := by
  induction table with
  | nil => rfl
  | cons entry tail ih =>
    rcases entry with ⟨other, value⟩
    have different := absent (other, value) (by simp)
    have tailAbsent := ih (fun x membership => absent x (by simp [membership]))
    simp [Table.lookup, tailAbsent, different]

theorem evaluate_rule_origin (observed : Table Action Bool) (inputs : Table Action (List Action))
    (evaluated : Evaluation) (rule : PlannedRule) {entry : Contribution}
    (recorded : entry ∈ (evaluateRule observed inputs evaluated rule).contributions) :
    entry ∈ evaluated.contributions ∨ entry.position ∈ rule.source.declaredComponents := by
  cases form : rule.source.rule.conclusion with
  | act action =>
    by_cases triggered : evaluateCondition (actionInput observed inputs evaluated) evaluated
        rule.source.rule.condition = true <;>
      exact Or.inl (by simpa [evaluateRule, form, triggered] using recorded)
  | rel relation =>
    simp only [evaluateRule, form] at recorded
    rcases List.mem_append.mp recorded with new | old
    · obtain ⟨position, declared, rfl⟩ := List.mem_map.mp new
      exact Or.inr declared
    · exact Or.inl old

theorem evaluation_has_no_undeclared_contributions
    (observed : Table Action Bool) (inputs : Table Action (List Action)) (rules : List PlannedRule)
    (initial : Evaluation) {entry : Contribution}
    (recorded : entry ∈ (rules.foldl (evaluateRule observed inputs) initial).contributions) :
    entry ∈ initial.contributions ∨ ∃ rule ∈ rules, entry.position ∈ rule.source.declaredComponents := by
  induction rules generalizing initial with
  | nil => exact Or.inl recorded
  | cons first rest ih =>
    rcases ih (evaluateRule observed inputs initial first) recorded with prior | ⟨source, inRest, declared⟩
    · rcases evaluate_rule_origin observed inputs initial first prior with older | current
      · exact Or.inl older
      · exact Or.inr ⟨first, by simp, current⟩
    · exact Or.inr ⟨source, by simp [inRest], declared⟩

theorem public_state_has_no_undeclared_key (observed : Table Action Bool) (plan : EvaluationPlan)
    {position : JuralRelation} {status : TDNU}
    (present : (position, status) ∈ publicState (evaluatePlan observed plan)) :
    ∃ rule ∈ plan.orderedRules, position ∈ rule.source.declaredComponents := by
  obtain ⟨candidate, membership, projected⟩ := List.mem_filterMap.mp present
  change candidate ∈ sortDistinct ((evaluatePlan observed plan).contributions.map Contribution.position) at membership
  dsimp at projected
  split at projected
  · contradiction
  · have same : candidate = position := by
      injection projected with samePair
      exact congrArg Prod.fst samePair
    subst candidate
    obtain ⟨entry, recorded, rfl⟩ := List.mem_map.mp ((mem_sortDistinct _ _).mp membership)
    have origin := evaluation_has_no_undeclared_contributions observed plan.matchingInputs plan.orderedRules
      {} recorded
    simpa using origin

theorem query_undefined_without_candidate (context : Context) (plan : EvaluationPlan)
    (prepared : prepare context = .ok plan) (target component : JuralRelation)
    (scope : validateRelationScope context target = .ok ()) (canonical : relationComponents target = [component])
    (absent : ∀ rule ∈ plan.orderedRules, component ∉ rule.source.declaredComponents) :
    query context target = .ok .u := by
  apply no_matching_component_is_undefined context target component
    (publicState (evaluatePlan context.observations plan))
  · simp [queryAll, prepared, bind, Except.bind, pure, Except.pure]
  · exact scope
  · exact canonical
  · apply table_lookup_none_of_no_key
    intro entry present same
    rcases entry with ⟨position, status⟩
    change position = component at same
    subst position
    obtain ⟨rule, registered, declared⟩ := public_state_has_no_undeclared_key _ _ present
    exact absent rule registered declared

theorem ross_shield_duty (context : Context) (plan : EvaluationPlan) (first alternative : Action)
    (holder counterparty : Agent) (target : JurisdictionId) (component : JuralRelation)
    (prepared : prepare context = .ok plan)
    (scope : validateRelationScope context ⟨.duty, .elective first alternative, holder, counterparty, target⟩ = .ok ())
    (canonical : relationComponents ⟨.duty, .elective first alternative, holder, counterparty, target⟩ =
      [component])
    (absent : ∀ rule ∈ plan.orderedRules, component ∉ rule.source.declaredComponents) :
    query context ⟨.duty, .elective first alternative, holder, counterparty, target⟩ = .ok .u :=
  query_undefined_without_candidate context plan prepared _ component scope canonical absent

theorem ross_shield_power (context : Context) (plan : EvaluationPlan) (first alternative : Action)
    (holder counterparty : Agent) (target : JurisdictionId) (component : JuralRelation)
    (prepared : prepare context = .ok plan)
    (scope : validateRelationScope context ⟨.power, .elective first alternative, holder, counterparty, target⟩ = .ok ())
    (canonical : relationComponents ⟨.power, .elective first alternative, holder, counterparty, target⟩ =
      [component])
    (absent : ∀ rule ∈ plan.orderedRules, component ∉ rule.source.declaredComponents) :
    query context ⟨.power, .elective first alternative, holder, counterparty, target⟩ = .ok .u :=
  query_undefined_without_candidate context plan prepared _ component scope canonical absent

end HMC
