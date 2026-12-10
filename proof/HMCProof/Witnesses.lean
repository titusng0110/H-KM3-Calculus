import HMCProof.Properties

namespace HMC
namespace Witnesses

deriving instance DecidableEq for Except

def forum : JurisdictionId := "contract"
def court : JurisdictionId := "court"
def seller : Agent := "seller"
def buyer : Agent := "buyer"

def a : Action := .atom "deliver" seller world
def b : Action := .atom "pack" seller world
def c : Action := .atom "certify" seller world
def storm : Action := .atom "storm" world world
def notice : Action := .atom "notify" forum forum

def duty (action : Action) : JuralRelation := ⟨.duty, action, seller, buyer, forum⟩
def privilege (action : Action) : JuralRelation := ⟨.privilege, action, seller, buyer, forum⟩
def power (action : Action) : JuralRelation := ⟨.power, action, seller, buyer, forum⟩
def immunity (action : Action) : JuralRelation := ⟨.immunity, action, buyer, seller, forum⟩

def norm (priority : Priority) (condition : Element) (relation : JuralRelation) : Rule :=
  ⟨priority, condition, .rel relation⟩

def snapshot (rules : List Rule) (observed : Table Action Bool := []) : Context :=
  ⟨[(forum, ⟨forum, 10, rules⟩)], observed⟩

theorem ross_duty_countermodel :
    let ctx := snapshot [norm 1 .always (duty a)]
    query ctx (duty a) = .ok .t ∧ query ctx (duty (.elective a b)) = .ok .u := by decide +kernel

theorem ross_power_countermodel :
    let ctx := snapshot [norm 1 .always (power a)]
    query ctx (power a) = .ok .t ∧ query ctx (power (.elective a b)) = .ok .u := by decide +kernel

theorem absence_of_duty_does_not_establish_privilege :
    query (snapshot []) (duty a) = .ok .u ∧
      query (snapshot []) (privilege (.negate a)) = .ok .u := by decide +kernel

theorem absence_of_power_does_not_establish_immunity :
    query (snapshot []) (power a) = .ok .u ∧
      query (snapshot []) (immunity a) = .ok .u := by decide +kernel

theorem privilege_joint_non_distributivity :
    let ctx := snapshot [norm 1 .always (privilege (.joint a b))]
    query ctx (privilege (.joint b a)) = .ok .t ∧
      query ctx (privilege a) = .ok .u ∧ query ctx (privilege b) = .ok .u := by decide +kernel

theorem immunity_elective_non_distributivity :
    let ctx := snapshot [norm 1 .always (immunity (.elective b a)),
      norm 2 .always (power a), norm 3 .always (power b)]
    query ctx (immunity (.elective a b)) = .ok .t ∧
      query ctx (power a) = .ok .t ∧ query ctx (power b) = .ok .t := by decide +kernel

theorem joint_duty_severs_and_public_query_rejects_bundle :
    let bundle := duty (.joint a b)
    let ctx := snapshot [norm 1 .always bundle]
    queryAll ctx = .ok [(duty a, .t), (duty b, .t)] ∧
      query ctx bundle = .error (.nonAtomicQuery bundle) := by decide +kernel

theorem joint_power_severs_and_public_query_rejects_bundle :
    let bundle := power (.joint a b)
    let ctx := snapshot [norm 1 .always bundle]
    queryAll ctx = .ok [(power a, .t), (power b, .t)] ∧
      query ctx bundle = .error (.nonAtomicQuery bundle) := by decide +kernel

theorem internal_joint_prerequisite_uses_every_component :
    let target := power c
    let listeners := [norm 1 .always (duty a),
      norm 3 (.requireRelation (duty (.joint a b))) target]
    query (snapshot (norm 2 .always (duty b) :: listeners)) target = .ok .t ∧
      query (snapshot (norm 2 .never (duty b) :: listeners)) target = .ok .n := by decide +kernel

theorem inconsistent_single_duty_conclusion_rejected :
    let both := duty (.joint (.joint a b) (.elective (.negate a) (.negate b)))
    validate (snapshot [norm 1 .never both]) = .error (.inconsistentDuties (forum, 1)) := by decide +kernel

theorem cross_rule_opposite_duties_preempt :
    let ctx := snapshot [norm 1 .always (duty a), norm 2 .always (duty (.negate a))]
    query ctx (duty a) = .ok .d ∧ query ctx (duty (.negate a)) = .ok .t := by decide +kernel

theorem priority_revival_witness :
    let ctx := snapshot [norm 1 .always (duty a), norm 2 .always (duty (.negate a)),
      norm 3 .always (privilege a)]
    query ctx (duty a) = .ok .t ∧ query ctx (duty (.negate a)) = .ok .d ∧
      query ctx (privilege a) = .ok .t := by decide +kernel

theorem remedial_duty_does_not_oblige_nonperformance :
    let ctx := snapshot [norm 1 .always (duty a), norm 2 (.not (.requireAction a)) (duty b)] [(a, false)]
    query ctx (duty a) = .ok .t ∧ query ctx (duty b) = .ok .t ∧
      query ctx (duty (.negate a)) = .ok .u := by decide +kernel

theorem observation_change_can_activate_duty :
    let rules := [norm 1 (.requireAction a) (duty b)]
    query (snapshot rules [(a, false)]) (duty b) = .ok .n ∧
      query (snapshot rules [(a, true)]) (duty b) = .ok .t := by decide +kernel

theorem joint_exclusion_defeats_weakest_support :
    let exclude := privilege (.negate (.joint a b))
    let ctx := snapshot [norm 10 .always (duty a), norm 15 .always exclude, norm 20 .always (duty b)]
    query ctx (duty a) = .ok .d ∧ query ctx (duty b) = .ok .t ∧
      query ctx exclude = .ok .t := by decide +kernel

theorem joint_exclusion_defeats_tied_components :
    let exclude := privilege (.negate (.joint a b))
    let joint := norm 10 .always (duty (.joint a b))
    let ctx := snapshot [joint, norm 15 .always exclude]
    let independent := snapshot [joint, norm 15 .always exclude, norm 5 .always (duty a)]
    query ctx (duty a) = .ok .d ∧ query ctx (duty b) = .ok .d ∧
      query independent (duty a) = .ok .t ∧ query independent (duty b) = .ok .d := by decide +kernel

theorem superior_joint_support_defeats_exclusion :
    let exclude := privilege (.negate (.joint a b))
    let ctx := snapshot [norm 10 .always exclude, norm 20 .always (duty (.joint a b))]
    query ctx exclude = .ok .d := by decide +kernel

theorem dormant_companion_cannot_defeat_a_component :
    let ctx := snapshot [norm 10 .always (duty a),
      norm 15 .always (privilege (.negate (.joint a b))), norm 20 .never (duty b)]
    query ctx (duty a) = .ok .t ∧ query ctx (duty b) = .ok .n := by decide +kernel

theorem lex_superior_across_sources_witness :
    let ctx : Context := ⟨[(forum, ⟨forum, 10, [norm 999 .always (duty a)]⟩),
      (court, ⟨court, 20, [norm 0 .always (privilege (.negate a))]⟩)], []⟩
    query ctx (duty a) = .ok .d := by decide +kernel

theorem power_immunity_witness :
    let ctx := snapshot [norm 1 .always (power a), norm 2 .always (immunity a)]
    query ctx (power a) = .ok .d ∧ query ctx (immunity a) = .ok .t := by decide +kernel

theorem emission_is_visible_to_its_dependents :
    let rules := [⟨1, .requireAction storm, .act notice⟩,
      norm 2 (.requireAction notice) (duty a),
      norm 3 (.requireRelation (duty a)) (power b)]
    query (snapshot rules [(storm, true)]) (power b) = .ok .t ∧
      query (snapshot rules [(storm, false)]) (power b) = .ok .n := by decide +kernel

theorem wildcard_performance_does_not_transfer_liability :
    let delegable := duty (.atom "deliver" anyone world)
    let performance := .atom "deliver" "FedEx" world
    let natural := .atom "deliver" world world
    let rules := [norm 1 .always delegable, norm 2 (.requireAction delegable.action) (power c)]
    query (snapshot rules [(performance, true)]) (power c) = .ok .t ∧
      query (snapshot rules [(natural, true)]) (power c) = .ok .n ∧
      query (snapshot rules [(performance, true)]) { delegable with holder := "FedEx" } = .ok .u := by
  decide +kernel

theorem wildcard_action_cannot_be_emitted :
    let action := Action.atom "notify" anyone forum
    validate (snapshot [⟨1, .always, .act action⟩]) =
      .error (.unauthorizedInstitutionalAction (forum, 1) action) := by decide +kernel

theorem mixed_cycle_diagnostic_excludes_downstream_rules :
    let rules := [⟨1, .requireRelation (duty a), .act notice⟩,
      norm 2 (.requireAction notice) (duty a), norm 3 (.requireRelation (duty a)) (power b)]
    validate (snapshot rules) = .error (.cyclicDependencies [(forum, 1), (forum, 2)]) := by decide +kernel

theorem defeat_edges_can_close_a_cycle :
    let ctx := snapshot [norm 1 .always (duty a), norm 2 (.requireRelation (duty a)) (duty (.negate a))]
    validate ctx = .error (.cyclicDependencies [(forum, 1), (forum, 2)]) := by decide +kernel

theorem termination_needs_an_undefeated_delivery_duty_and_an_unexcused_delay :
    let suspended := Action.atom "delivery suspended" forum forum
    let grace := Action.atom "grace missed" forum forum
    let unexcused := Action.atom "delay unexcused" forum forum
    let entitlement := power (.atom "terminate" buyer forum)
    let rules := [norm 10 .always (duty a), norm 20 (.and (.requireRelation (duty a))
        (.and (.requireAction grace) (.requireAction unexcused))) entitlement,
      norm 30 (.requireAction suspended) (privilege (.negate a))]
    query (snapshot rules [(suspended, true), (grace, true), (unexcused, true)]) entitlement = .ok .n ∧
      query (snapshot rules [(suspended, false), (grace, true), (unexcused, false)]) entitlement = .ok .n ∧
      query (snapshot rules [(suspended, false), (grace, true), (unexcused, true)]) entitlement = .ok .t := by
  decide +kernel

end Witnesses
end HMC
