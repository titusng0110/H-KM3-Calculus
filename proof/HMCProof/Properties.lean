import HMCProof.Evaluation

namespace HMC

theorem action_equivalence_refl (a : Action) : equivalentAction a a = true := by
  simp [equivalentAction]

theorem action_equivalence_symm {a b : Action} (h : equivalentAction a b = true) :
    equivalentAction b a = true := by
  simp only [equivalentAction, decide_eq_true_eq] at *
  exact h.symm

theorem action_equivalence_trans {a b c : Action}
    (hab : equivalentAction a b = true) (hbc : equivalentAction b c = true) :
    equivalentAction a c = true := by
  simp only [equivalentAction, decide_eq_true_eq] at *
  exact hab.trans hbc

theorem factual_negation_involutive (facts : Action → Bool) (a : Action) :
    actionOccurred facts (.negate (.negate a)) = actionOccurred facts a := by
  simp [actionOccurred]

theorem factual_deMorgan_joint (facts : Action → Bool) (left right : Action) :
    actionOccurred facts (.negate (.joint left right)) =
      actionOccurred facts (.elective (.negate left) (.negate right)) := by
  simp [actionOccurred, Bool.not_and]

theorem factual_deMorgan_elective (facts : Action → Bool) (left right : Action) :
    actionOccurred facts (.negate (.elective left right)) =
      actionOccurred facts (.joint (.negate left) (.negate right)) := by
  simp [actionOccurred, Bool.not_or]

theorem precedence_irreflexive (source : SourcedRule) : outranks source source = false := by
  simp [outranks]

theorem precedence_asymmetric (first second : SourcedRule)
    (h : outranks first second = true) : outranks second first = false := by
  simp only [outranks, decide_eq_true_eq, decide_eq_false_iff_not] at *
  intro reverse
  rcases h with forward | ⟨same, forward⟩
  · rcases reverse with backward | ⟨same', _⟩
    · exact Int.lt_asymm forward backward
    · exact Int.lt_irrefl _ (same' ▸ forward)
  · rcases reverse with backward | ⟨_, backward⟩
    · exact Int.lt_irrefl _ (same ▸ backward)
    · exact Int.lt_asymm forward backward

theorem lex_superior (first second : SourcedRule)
    (h : first.sourcePriority > second.sourcePriority) : outranks first second = true := by
  simp [outranks, h]

theorem lex_specialis (first second : SourcedRule)
    (same : first.sourcePriority = second.sourcePriority)
    (h : first.rule.rulePriority > second.rule.rulePriority) : outranks first second = true := by
  simp [outranks, same, h]

theorem matching_position_scope (relation : JuralRelation) (candidate : JuralRelation)
    (matched : candidate ∈ relationComponents relation) :
    candidate.relationType = relation.relationType ∧
      candidate.holder = relation.holder ∧ candidate.counterparty = relation.counterparty ∧
      candidate.jurisdiction = relation.jurisdiction := by
  cases relation with
  | mk kind action holder counterparty jurisdiction =>
    cases kind <;> simp [relationComponents, normalizeRelation] at matched
    all_goals
      first
      | obtain ⟨part, _, same⟩ := matched
        rw [← same]
        exact ⟨rfl, rfl, rfl, rfl⟩
      | subst candidate
        exact ⟨rfl, rfl, rfl, rfl⟩

theorem normalized_relation_jurisdiction (relation : JuralRelation) :
    (normalizeRelation relation).jurisdiction = relation.jurisdiction := rfl

theorem wildcard_excludes_world : matchesAgent anyone world = false := by decide

theorem wildcard_matches_concrete_agent (actor : Agent) (person : actor ≠ world) :
    matchesAgent anyone actor = true := by
  simp [matchesAgent, person]

theorem named_actor_exact (pattern actual : Agent) (named : pattern ≠ anyone) :
    matchesAgent pattern actual = true ↔ pattern = actual := by
  simp [matchesAgent, named]

theorem wildcard_is_not_an_observed_deed (name : String) (grounding : JurisdictionId) :
    validateObservationShape (.atom name anyone grounding) =
      .error (.nonConcreteObservation (.atom name anyone grounding)) := by
  simp [validateObservationShape]

theorem observation_needs_an_atom (context : Context) (action : Action) (value : Bool)
    (scope : validateActionScope context action = .ok ()) :
    observe action value context = (do
      validateObservationShape action
      pure { context with observations := context.observations.put action value }) := by
  simp [observe, scope, bind, Except.bind]

theorem observe_joint_rejected (context : Context) (left right : Action) (value : Bool)
    (scope : validateActionScope context (.joint left right) = .ok ()) :
    observe (.joint left right) value context = .error (.nonAtomicObservation (.joint left right)) := by
  simp [observation_needs_an_atom _ _ _ scope, validateObservationShape, bind, Except.bind]

theorem observe_elective_rejected (context : Context) (left right : Action) (value : Bool)
    (scope : validateActionScope context (.elective left right) = .ok ()) :
    observe (.elective left right) value context = .error (.nonAtomicObservation (.elective left right)) := by
  simp [observation_needs_an_atom _ _ _ scope, validateObservationShape, bind, Except.bind]

theorem observe_negated_rejected (context : Context) (action : Action) (value : Bool)
    (scope : validateActionScope context (.negate action) = .ok ()) :
    observe (.negate action) value context = .error (.nonAtomicObservation (.negate action)) := by
  simp [observation_needs_an_atom _ _ _ scope, validateObservationShape, bind, Except.bind]

theorem lookup_append_with_later_value [DecidableEq κ] (earlier later : Table κ ν)
    (key : κ) (value : ν) (recorded : later.lookup key = some value) :
    (earlier ++ later : Table κ ν).lookup key = some value := by
  induction earlier with
  | nil => exact recorded
  | cons entry tail ih =>
    rcases entry with ⟨other, prior⟩
    simp [Table.lookup, ih]

theorem observe_reads_back_latest_value (context updated : Context)
    (action : Action) (value : Bool) (success : observe action value context = .ok updated) :
    updated.observations.lookup action = some value ∧
      updated.jurisdictionRegistry = context.jurisdictionRegistry := by
  cases scope : validateActionScope context action with
  | error diagnostic => simp [observe, scope, bind, Except.bind] at success
  | ok _ =>
    cases shape : validateObservationShape action with
    | error diagnostic => simp [observe, scope, shape, bind, Except.bind] at success
    | ok _ =>
      simp [observe, scope, shape, bind, Except.bind, pure, Except.pure] at success
      subst updated
      constructor
      · unfold Table.put
        apply lookup_append_with_later_value
        simp [Table.lookup]
      · rfl

theorem status_active_iff (position : JuralRelation) (contributions : List Contribution) :
    statusFrom position contributions = .t ↔
      ∃ entry ∈ contributions, entry.position = position ∧ entry.status = .t := by
  induction contributions with
  | nil => simp [statusFrom]
  | cons first rest ih =>
    by_cases same : first.position = position <;>
      simp [statusFrom, same, support_true_iff, ih]

theorem status_undefined_of_no_contributions (position : JuralRelation) (contributions : List Contribution)
    (absent : ∀ entry ∈ contributions, entry.position ≠ position) :
    statusFrom position contributions = .u := by
  induction contributions with
  | nil => rfl
  | cons first rest ih =>
    have firstDifferent := absent first (by simp)
    simp [statusFrom, firstDifferent, ih (fun entry included => absent entry (by simp [included]))]

theorem queryAll_excludes_undefined (context : Context) (state : LegalState)
    (successful : queryAll context = .ok state) {position : JuralRelation} {status : TDNU}
    (present : (position, status) ∈ state) : status ≠ .u := by
  cases prep : prepare context with
  | error diagnostic =>
    simp [queryAll, prep, Except.bind, bind] at successful
  | ok plan =>
    simp [queryAll, prep, Except.bind, bind, pure, Except.pure] at successful
    subst state
    rw [publicState, List.mem_filterMap] at present
    obtain ⟨candidate, _, projection⟩ := present
    dsimp at projection
    by_cases unknown : statusFrom candidate (evaluatePlan context.observations plan).contributions = .u
    · simp [unknown] at projection
    · simp [unknown] at projection
      exact projection.2 ▸ unknown

theorem successful_query_requires_validation (context : Context) (position : JuralRelation) (answer : TDNU)
    (successful : query context position = .ok answer) : validate context = .ok () := by
  cases prep : prepare context with
  | error diagnostic => simp [query, queryAll, prep, Except.bind, bind] at successful
  | ok plan => simp [validate, prep, Except.map]

theorem successful_queryAll_requires_validation (context : Context) (state : LegalState)
    (successful : queryAll context = .ok state) : validate context = .ok () := by
  cases prep : prepare context with
  | error diagnostic => simp [queryAll, prep, Except.bind, bind] at successful
  | ok plan => simp [validate, prep, Except.map]

theorem query_agrees_with_snapshot (context : Context) (target component : JuralRelation)
    (state : LegalState) (snapshot : queryAll context = .ok state)
    (scope : validateRelationScope context target = .ok ()) (parts : relationComponents target = [component]) :
    query context target = .ok ((state.lookup component).getD .u) := by
  simp [query, snapshot, scope, atomicComponent, parts, Except.bind, bind, pure, Except.pure]

theorem non_atomic_query_rejected (context : Context) (target : JuralRelation)
    (state : LegalState) (snapshot : queryAll context = .ok state)
    (scope : validateRelationScope context target = .ok ())
    (nonAtomic : ∀ part, relationComponents target ≠ [part]) :
    query context target = .error (.nonAtomicQuery target) := by
  cases parts : relationComponents target with
  | nil => simp [query, snapshot, scope, atomicComponent, parts, Except.bind, bind]
  | cons first tail =>
    cases tail with
    | nil => exact False.elim (nonAtomic first parts)
    | cons second rest => simp [query, snapshot, scope, atomicComponent, parts, Except.bind, bind]

theorem no_matching_component_is_undefined (context : Context) (target component : JuralRelation)
    (state : LegalState) (snapshot : queryAll context = .ok state)
    (scope : validateRelationScope context target = .ok ()) (parts : relationComponents target = [component])
    (absent : state.lookup component = none) :
    query context target = .ok .u := by
  simp [query_agrees_with_snapshot context target component state snapshot scope parts, absent]

end HMC
