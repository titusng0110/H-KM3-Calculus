import HMCProof.DefeatSoundness
import HMCProof.Witnesses

namespace HMC

/-- Exercise requires both a factual request and an effective legal power. -/
def powerExerciseCondition (action : Action) (holder counterparty : Agent)
    (target : JurisdictionId) (request : Action) : Element :=
  .and (.requireRelation ⟨.power, action, holder, counterparty, target⟩) (.requireAction request)

theorem inactive_power_blocks_requested_exercise (facts : Action → Bool) (evaluated : Evaluation)
    (action request : Action) (holder counterparty : Agent) (target : JurisdictionId)
    (noPower : relationStatus evaluated ⟨.power, action, holder, counterparty, target⟩ ≠ .t) :
    evaluateCondition facts evaluated (powerExerciseCondition action holder counterparty target request) =
      false := by
  simp [powerExerciseCondition, evaluateCondition, noPower]

theorem authorized_exercise_needs_a_request (facts : Action → Bool) (evaluated : Evaluation)
    (action request : Action) (holder counterparty : Agent) (target : JurisdictionId)
    (noRequest : actionOccurred facts request = false) :
    evaluateCondition facts evaluated (powerExerciseCondition action holder counterparty target request) =
      false := by
  simp [powerExerciseCondition, evaluateCondition, noRequest]

/-- Hartian nullity at the evaluator boundary. Even a supplied request
    cannot change the institutional state through a guarded exercise rule
    unless the queried power is active. -/
theorem hartian_nullity_for_guarded_act (observed : Table Action Bool)
    (inputs : Table Action (List Action)) (evaluated : Evaluation) (plan : PlannedRule)
    (action request deed : Action) (holder counterparty : Agent) (target : JurisdictionId)
    (guard : plan.source.rule.condition = powerExerciseCondition action holder counterparty target request)
    (conclusion : plan.source.rule.conclusion = .act deed)
    (noPower : relationStatus evaluated ⟨.power, action, holder, counterparty, target⟩ ≠ .t) :
    evaluateRule observed inputs evaluated plan = evaluated := by
  apply inactive_act_does_not_emit observed inputs evaluated plan deed conclusion
  rw [guard]
  exact inactive_power_blocks_requested_exercise _ evaluated action request holder counterparty target noPower

theorem authorized_requested_exercise_emits (observed : Table Action Bool)
    (inputs : Table Action (List Action)) (evaluated : Evaluation) (plan : PlannedRule)
    (action request deed : Action) (holder counterparty : Agent) (target : JurisdictionId)
    (guard : plan.source.rule.condition = powerExerciseCondition action holder counterparty target request)
    (conclusion : plan.source.rule.conclusion = .act deed)
    (hasPower : relationStatus evaluated ⟨.power, action, holder, counterparty, target⟩ = .t)
    (requested : actionOccurred (actionInput observed inputs evaluated) request = true) :
    (evaluateRule observed inputs evaluated plan).emittedActions = deed :: evaluated.emittedActions := by
  apply active_act_emits_its_deed observed inputs evaluated plan deed conclusion
  simp [guard, powerExerciseCondition, evaluateCondition, hasPower, requested]

namespace Witnesses

theorem immunity_renders_attempted_exercise_inoperative :
    let request := Action.atom "attempt to cancel" seller world
    let perform := ⟨3, powerExerciseCondition c seller buyer forum request, Conclusion.act notice⟩
    let rules := [norm 1 .always (power c), perform, norm 4 (.requireAction notice) (duty b)]
    let authorized := snapshot rules [(request, true)]
    let withImmunity := snapshot (norm 2 .always (immunity c) :: rules) [(request, true)]
    query authorized (duty b) = .ok .t ∧
      query withImmunity (power c) = .ok .d ∧
      query withImmunity (immunity c) = .ok .t ∧
      query withImmunity (duty b) = .ok .n := by decide +kernel

theorem attempted_exercise_without_a_definition_is_rejected :
    let request := Action.atom "attempt to cancel" seller world
    let perform := ⟨3, powerExerciseCondition c seller buyer forum request, Conclusion.act notice⟩
    validate (snapshot [perform] [(request, true)]) =
      .error (.requiringUndefinedRelation (forum, 3) (power c)) := by decide +kernel

end Witnesses
end HMC
