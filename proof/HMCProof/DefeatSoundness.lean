import HMCProof.Jurisprudence

namespace HMC

/-- Any nonempty completion of a planned conflict loses at least one
    position. A singleton loses directly. A tie either meets a singleton
    defeat already, or loses as a group. -/
theorem defeatSelection_blocks (conflicts : List (List JuralRelation)) (group : List JuralRelation)
    (possible : group ∈ conflicts) (nonempty : group ≠ []) :
    ∃ member ∈ group, member ∈ defeatSelection conflicts := by
  let singles := (conflicts.filter fun members => decide (members.length = 1)).flatten
  have useSingleton : ∀ member ∈ singles, member ∈ defeatSelection conflicts := by
    intro member included
    exact List.mem_append_left _ included
  by_cases single : group.length = 1
  · obtain ⟨member, included⟩ := List.exists_mem_of_ne_nil group nonempty
    have groupIncluded : group ∈ conflicts.filter (fun members => decide (members.length = 1)) :=
      List.mem_filter.mpr ⟨possible, decide_eq_true single⟩
    exact ⟨member, included, useSingleton member (List.mem_flatten.mpr ⟨group, groupIncluded, included⟩)⟩
  · by_cases intersects : group.any singles.contains = true
    · obtain ⟨member, included, earlierDefeat⟩ := List.any_eq_true.mp intersects
      exact ⟨member, included, useSingleton member (List.contains_iff_mem.mp earlierDefeat)⟩
    · have positive : 0 < group.length := List.length_pos_iff.mpr nonempty
      have multiple : 1 < group.length := by omega
      obtain ⟨member, included⟩ := List.exists_mem_of_ne_nil group nonempty
      have tied : group ∈ conflicts.filter (fun members =>
          decide (members.length > 1) && !(members.any singles.contains)) :=
        List.mem_filter.mpr ⟨possible, by simp [multiple, intersects]⟩
      exact ⟨member, included, List.mem_append_right _ (List.mem_flatten.mpr ⟨group, tied, included⟩)⟩

theorem planned_conflict_blocks_weakest_support (evaluated : Evaluation) (rule : PlannedRule)
    (defeat : Defeat) (planned : defeat ∈ rule.defeats)
    (outstanding : unfilled evaluated defeat ≠ [])
    (covered : ∀ position ∈ unfilled evaluated defeat, position ∈ rule.source.declaredComponents) :
    ∃ position ∈ unfilled evaluated defeat, position ∈ defeatedComponents evaluated rule := by
  apply defeatSelection_blocks
  · apply List.mem_filter.mpr
    constructor
    · exact List.mem_map.mpr ⟨defeat, planned, rfl⟩
    · exact List.all_eq_true.mpr fun position involved => List.contains_iff_mem.mpr (covered position involved)
  · exact outstanding

theorem direct_opposition_blocks_unique_loser (evaluated : Evaluation) (rule : PlannedRule)
    (defeat : Defeat) (position : JuralRelation) (planned : defeat ∈ rule.defeats)
    (outstanding : unfilled evaluated defeat = [position])
    (owned : position ∈ rule.source.declaredComponents) :
    position ∈ defeatedComponents evaluated rule := by
  have nonempty : unfilled evaluated defeat ≠ [] := by simp [outstanding]
  obtain ⟨member, included, lost⟩ := planned_conflict_blocks_weakest_support evaluated rule defeat
    planned nonempty (by simp [outstanding, owned])
  simp [outstanding] at included
  exact included ▸ lost

theorem defeated_support_cannot_supply_an_effective_position (triggered : Bool) :
    contributionStatus triggered true ≠ .t := by cases triggered <;> decide

theorem inactive_act_does_not_emit (observed : Table Action Bool) (inputs : Table Action (List Action))
    (evaluated : Evaluation) (plan : PlannedRule) (action : Action)
    (act : plan.source.rule.conclusion = .act action)
    (dormant : evaluateCondition (actionInput observed inputs evaluated) evaluated
      plan.source.rule.condition = false) :
    evaluateRule observed inputs evaluated plan = evaluated := by
  simp [evaluateRule, act, dormant]

theorem active_act_emits_its_deed (observed : Table Action Bool) (inputs : Table Action (List Action))
    (evaluated : Evaluation) (plan : PlannedRule) (action : Action)
    (act : plan.source.rule.conclusion = .act action)
    (triggered : evaluateCondition (actionInput observed inputs evaluated) evaluated
      plan.source.rule.condition = true) :
    (evaluateRule observed inputs evaluated plan).emittedActions =
      action :: evaluated.emittedActions := by
  simp [evaluateRule, act, triggered]

theorem authority_forbids_world_actor (context : Context) (source : SourcedRule)
    (name : String) (grounding : JurisdictionId) (act : source.rule.conclusion = .act (.atom name world grounding)) :
    validateAuthority context source =
      .error (.unauthorizedInstitutionalAction source.id (.atom name world grounding)) := by
  simp [validateAuthority, act, outsideAuthority, throw]
  rfl

theorem authority_forbids_world_grounding (context : Context) (source : SourcedRule)
    (name : String) (actor : Agent) (act : source.rule.conclusion = .act (.atom name actor world)) :
    validateAuthority context source =
      .error (.unauthorizedInstitutionalAction source.id (.atom name actor world)) := by
  simp [validateAuthority, act, outsideAuthority, throw]
  rfl

theorem authority_forbids_wildcard_actor (context : Context) (source : SourcedRule)
    (name : String) (grounding : JurisdictionId) (act : source.rule.conclusion = .act (.atom name anyone grounding)) :
    validateAuthority context source =
      .error (.unauthorizedInstitutionalAction source.id (.atom name anyone grounding)) := by
  simp [validateAuthority, act, throw]
  rfl

theorem authority_forbids_commanding_superior (context : Context) (source : SourcedRule)
    (name : String) (actor : Agent) (grounding : JurisdictionId) (superior : Jurisdiction)
    (act : source.rule.conclusion = .act (.atom name actor grounding))
    (registered : context.jurisdictionRegistry.lookup actor = some superior)
    (higher : superior.jurisdictionPriority > source.sourcePriority) :
    validateAuthority context source =
      .error (.unauthorizedInstitutionalAction source.id (.atom name actor grounding)) := by
  simp [validateAuthority, act, outsideAuthority, registered, higher, throw]
  rfl

theorem authority_forbids_acting_in_superior (context : Context) (source : SourcedRule)
    (name : String) (actor : Agent) (grounding : JurisdictionId) (superior : Jurisdiction)
    (act : source.rule.conclusion = .act (.atom name actor grounding))
    (registered : context.jurisdictionRegistry.lookup grounding = some superior)
    (higher : superior.jurisdictionPriority > source.sourcePriority) :
    validateAuthority context source =
      .error (.unauthorizedInstitutionalAction source.id (.atom name actor grounding)) := by
  simp [validateAuthority, act, outsideAuthority, registered, higher, throw]
  rfl

/-- Certificate of the rule removals performed by Kahn's algorithm. -/
inductive KahnTrace : Graph → List RuleId → Prop where
  | done : KahnTrace [] []
  | step (graph : Graph) (entry : RuleId × List RuleId) (tail : List RuleId)
      (hasRule : entry ∈ graph) (isReady : ready graph entry = true)
      (rest : KahnTrace (graph.filter fun candidate => decide (candidate.1 ≠ entry.1)) tail) :
      KahnTrace graph (entry.1 :: tail)

theorem ready_rule_has_no_remaining_prerequisite (graph : Graph) (entry : RuleId × List RuleId)
    (isReady : ready graph entry = true) (prerequisite : RuleId)
    (listed : prerequisite ∈ entry.2) : prerequisite ∉ graph.map Prod.fst := by
  have gone := List.all_eq_true.mp isReady prerequisite listed
  intro present
  rw [List.contains_iff_mem.mpr present] at gone
  contradiction

theorem kahn_certifies_dependency_order (fuel : Nat) (graph : Graph) (ordered : List RuleId)
    (success : kahn fuel graph = .ok ordered) : KahnTrace graph ordered := by
  induction fuel generalizing graph ordered with
  | zero =>
    cases graph <;> simp [kahn] at success
    subst ordered
    exact .done
  | succ fuel ih =>
    cases graph with
    | nil =>
      simp [kahn] at success
      subst ordered
      exact .done
    | cons entry tail =>
      let remaining := entry :: tail
      change kahn (fuel + 1) remaining = .ok ordered at success
      cases selected : remaining.find? (ready remaining) with
      | none => simp [remaining, kahn, selected] at success
      | some chosen =>
        rcases chosen with ⟨id, dependencies⟩
        simp [remaining, kahn, selected, bind, Except.bind] at success
        cases next : kahn fuel (remaining.filter fun candidate => decide (candidate.1 ≠ id)) with
        | error diagnostic =>
          simp [remaining] at next
          simp [next] at success
        | ok orderedTail =>
          have tailTrace := ih _ _ next
          simp [remaining] at next
          simp [next, pure, Except.pure] at success
          subst ordered
          exact .step remaining (id, dependencies) orderedTail
            (List.mem_of_find?_eq_some selected) (List.find?_some selected) tailTrace

end HMC
