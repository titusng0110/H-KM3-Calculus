import HKM3Proof.Evaluator

namespace HKM3

/-- Normalized action equivalence is reflexive, symmetric, and transitive. -/
theorem action_equivalence_refl (action : Action) : equivalentAction action action = true := by
  simp [equivalentAction]

theorem action_equivalence_symm (first second : Action)
    (equivalent : equivalentAction first second = true) : equivalentAction second first = true := by
  simp only [equivalentAction, beq_iff_eq] at equivalent ⊢
  exact equivalent.symm

theorem action_equivalence_trans (first second third : Action)
    (firstEquivalent : equivalentAction first second = true)
    (secondEquivalent : equivalentAction second third = true) : equivalentAction first third = true := by
  simp only [equivalentAction, beq_iff_eq] at firstEquivalent secondEquivalent ⊢
  exact firstEquivalent.trans secondEquivalent

/-- A strict priority cannot outrank itself. -/
theorem precedence_irreflexive (rule : IndexedRule) : higher rule rule = false := by
  simp [higher]

/-- The lexicographic priority relation is asymmetric. -/
theorem precedence_asymmetric (first second : IndexedRule)
    (firstHigher : higher first second = true) : higher second first = false := by
  cases reverseResult : higher second first with
  | false => rfl
  | true =>
    simp only [higher, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at firstHigher reverseResult
    exfalso
    rcases firstHigher with higherJurisdiction | ⟨sameJurisdiction, higherLocal⟩
    · rcases reverseResult with reverseJurisdiction | ⟨sameReverse, _⟩
      · exact Int.lt_asymm higherJurisdiction reverseJurisdiction
      · rw [sameReverse] at higherJurisdiction
        exact Int.lt_irrefl _ higherJurisdiction
    · rcases reverseResult with reverseJurisdiction | ⟨_, reverseLocal⟩
      · rw [sameJurisdiction] at reverseJurisdiction
        exact Int.lt_irrefl _ reverseJurisdiction
      · exact Int.lt_asymm higherLocal reverseLocal

/-- At a single core value, affirmation and denial cannot both hold. -/
theorem core_affirmation_and_denial_disjoint (value : M3) :
    ¬ (value = .t ∧ value = .f) := by
  cases value <;> simp

/-- Abstention establishes neither the positive nor the negative projection. -/
theorem abstention_has_no_positive_or_negative_projection :
    ((M3.u == M3.t) = false) ∧ ((M3.u == M3.f) = false) := by
  decide

/-- A compound observation is rejected at the input boundary. -/
theorem observe_joint_rejected (left right : Action) (value : Bool) (context : Context) :
    observe (.joint left right) value context = .error (.nonAtomicObservation (.joint left right)) := rfl

theorem observe_elective_rejected (left right : Action) (value : Bool) (context : Context) :
    observe (.elective left right) value context = .error (.nonAtomicObservation (.elective left right)) := rfl

theorem observe_negated_rejected (action : Action) (value : Bool) (context : Context) :
    observe (.negate action) value context = .error (.nonAtomicObservation (.negate action)) := rfl

/-- A successful query can occur only after validation succeeds. -/
theorem successful_query_requires_validation (context : Context) (relation : JuralRelation) (answer : Bool)
    (success : query context relation = .ok answer) : validate context = .ok () := by
  cases result : prepare context with
  | error failure =>
    have queryFailure : query context relation = .error failure := by
      unfold query
      rw [result]
      rfl
    rw [queryFailure] at success
    cases success
  | ok prepared =>
    unfold validate
    rw [result]
    rfl

end HKM3
