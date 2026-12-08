import HKM3Proof.Jurisprudence

/-! Concrete countermodels. `decide +kernel` checks each witness by kernel
    reduction; no native-decision axiom is used. -/
namespace HKM3

deriving instance DecidableEq for Except

private def exampleMail : Action := .atom "mail-letter" none
private def exampleBurn : Action := .atom "burn-letter" none
private def exampleRelation (kind : HohfeldianType) (action : Action) : JuralRelation :=
  ⟨kind, action, "sender", "recipient", "post-office"⟩
private def rossDutyContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [⟨1, .always, exampleRelation .duty exampleMail⟩]⟩ emptyContext
private def rossPowerContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [⟨1, .always, exampleRelation .power exampleMail⟩]⟩ emptyContext
private def emptyExampleContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet []⟩ emptyContext
private def jointPrivilegeContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .privilege (.joint exampleMail exampleBurn)⟩]⟩ emptyContext
private def exampleImmunity (action : Action) : JuralRelation :=
  ⟨.immunity, action, "recipient", "sender", "post-office"⟩
private def electiveImmunityContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .power exampleMail⟩,
    ⟨2, .always, exampleRelation .power exampleBurn⟩,
    ⟨3, .always, exampleImmunity (.elective exampleMail exampleBurn)⟩]⟩ emptyContext
private def jointPowerDenialContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .power (.joint exampleMail exampleBurn)⟩,
    ⟨2, .always, exampleImmunity (.joint exampleMail exampleBurn)⟩]⟩ emptyContext
private def jointDutyDenialContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .duty (.joint exampleMail exampleBurn)⟩,
    ⟨2, .always, exampleRelation .privilege (.negate (.joint exampleMail exampleBurn))⟩]⟩ emptyContext
private def inconsistentContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .duty (.joint exampleMail exampleBurn)⟩,
    ⟨2, .always, exampleRelation .duty (.negate (.joint exampleMail exampleBurn))⟩]⟩ emptyContext
private def revivalContext : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .duty exampleMail⟩,
    ⟨2, .always, exampleRelation .duty (.negate exampleMail)⟩,
    ⟨3, .always, exampleRelation .privilege exampleMail⟩]⟩ emptyContext
private def remedialBase : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .always, exampleRelation .duty exampleMail⟩,
    ⟨2, .requireAction (.negate exampleMail), exampleRelation .duty exampleBurn⟩]⟩ emptyContext
private def remedialContext : Context :=
  (observe exampleMail false remedialBase).toOption.getD remedialBase
private def conditionalBase : Context :=
  addJurisdiction ⟨"post-office", 1, ruleSet [
    ⟨1, .requireAction exampleMail, exampleRelation .duty exampleBurn⟩]⟩ emptyContext
private def beforeObservation : Context :=
  (observe exampleMail false conditionalBase).toOption.getD conditionalBase
private def afterObservation : Context :=
  (observe exampleMail true conditionalBase).toOption.getD conditionalBase

/-- Concrete witness: a duty to mail does not entail a duty to mail or burn. -/
theorem ross_duty_countermodel :
    ∃ (context : Context) (action alternative : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      dutyQuery context action holder other jurisdiction = .ok true ∧
      dutyQuery context (.elective action alternative) holder other jurisdiction = .ok false := by
  refine ⟨rossDutyContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- The same concrete non-entailment for power. -/
theorem ross_power_countermodel :
    ∃ (context : Context) (action alternative : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      powerQuery context action holder other jurisdiction = .ok true ∧
      powerQuery context (.elective action alternative) holder other jurisdiction = .ok false := by
  refine ⟨rossPowerContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- Silence does not establish either a duty to refrain or the corresponding privilege. -/
theorem absence_of_duty_does_not_establish_privilege :
    ∃ (context : Context) (action : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      dutyQuery context (.negate action) holder other jurisdiction = .ok false ∧
      privilegeQuery context action holder other jurisdiction = .ok false := by
  refine ⟨emptyExampleContext, exampleMail, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- Silence does not establish either a power or the corresponding immunity. -/
theorem absence_of_power_does_not_establish_immunity :
    ∃ (context : Context) (action : Action) (powerHolder immuneHolder : Agent) (jurisdiction : JurisdictionId),
      powerQuery context action powerHolder immuneHolder jurisdiction = .ok false ∧
      immunityQuery context action immuneHolder powerHolder jurisdiction = .ok false := by
  refine ⟨emptyExampleContext, exampleMail, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- A privilege over a joint action need not establish privileges for either component. -/
theorem privilege_joint_non_distributivity :
    ∃ (context : Context) (first second : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      privilegeQuery context (.joint first second) holder other jurisdiction = .ok true ∧
      privilegeQuery context first holder other jurisdiction = .ok false ∧
      privilegeQuery context second holder other jurisdiction = .ok false := by
  refine ⟨jointPrivilegeContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- Immunity over an elective action need not remove powers over its alternatives. -/
theorem immunity_elective_non_distributivity :
    ∃ (context : Context) (first second : Action) (powerHolder immuneHolder : Agent)
      (jurisdiction : JurisdictionId),
      immunityQuery context (.elective first second) immuneHolder powerHolder jurisdiction = .ok true ∧
      powerQuery context first powerHolder immuneHolder jurisdiction = .ok true ∧
      powerQuery context second powerHolder immuneHolder jurisdiction = .ok true := by
  refine ⟨electiveImmunityContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- A joint power can be denied while both component powers remain established. -/
theorem joint_power_product_countermodel :
    ∃ (context : Context) (first second : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      powerQuery context first holder other jurisdiction = .ok true ∧
      powerQuery context second holder other jurisdiction = .ok true ∧
      powerQuery context (.joint first second) holder other jurisdiction = .ok false := by
  refine ⟨jointPowerDenialContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- Exact joint denial also refutes an unconditional duty product law. -/
theorem joint_duty_product_countermodel :
    ∃ (context : Context) (first second : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      dutyQuery context first holder other jurisdiction = .ok true ∧
      dutyQuery context second holder other jurisdiction = .ok true ∧
      dutyQuery context (.joint first second) holder other jurisdiction = .ok false := by
  refine ⟨jointDutyDenialContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- The consistency validator rejects a concrete pair of opposing duties. -/
theorem inconsistent_opposite_duties_rejected :
    ∃ (context : Context) (first second : JuralRelation),
      validate context = .error (.inconsistentDuties first second) ∧
      first.relationType = .duty ∧ second.relationType = .duty ∧
      first.action = negateAction second.action ∧
      first.holder = second.holder ∧ first.counterparty = second.counterparty ∧
      first.jurisdiction = second.jurisdiction := by
  refine ⟨inconsistentContext,
    exampleRelation .duty (normalizeAction (.negate (.joint exampleMail exampleBurn))),
    exampleRelation .duty (normalizeAction (.joint exampleMail exampleBurn)), ?_⟩
  decide +kernel

/-- A defeated contrary duty no longer prevents the original duty from reviving. -/
theorem priority_revival_witness :
    ∃ (context : Context) (action : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      dutyQuery context action holder other jurisdiction = .ok true ∧
      dutyQuery context (.negate action) holder other jurisdiction = .ok false ∧
      privilegeQuery context action holder other jurisdiction = .ok true := by
  refine ⟨revivalContext, exampleMail, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- Nonperformance can trigger a distinct remedial duty without a duty to refrain. -/
theorem remedial_duty_does_not_oblige_nonperformance :
    ∃ (context : Context) (primary remedy : Action) (holder other : Agent) (jurisdiction : JurisdictionId),
      context.observations.get? primary = some false ∧
      dutyQuery context primary holder other jurisdiction = .ok true ∧
      dutyQuery context remedy holder other jurisdiction = .ok true ∧
      dutyQuery context (.negate primary) holder other jurisdiction = .ok false := by
  refine ⟨remedialContext, exampleMail, exampleBurn, "sender", "recipient", "post-office", ?_⟩
  decide +kernel

/-- Changing a factual observation between snapshots can activate a duty. -/
theorem observation_change_can_activate_duty :
    ∃ (before after : Context) (action trigger : Action) (holder other : Agent)
      (jurisdiction : JurisdictionId),
      before.jurisdictions = after.jurisdictions ∧
      before.observations.get? trigger = some false ∧ after.observations.get? trigger = some true ∧
      dutyQuery before action holder other jurisdiction = .ok false ∧
      dutyQuery after action holder other jurisdiction = .ok true := by
  refine ⟨beforeObservation, afterObservation, exampleBurn, exampleMail,
    "sender", "recipient", "post-office", ?_⟩
  constructor
  · rfl
  · decide +kernel

end HKM3
