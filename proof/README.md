# HMC TDNU in Lean 4

This is the Lean translation of the current Haskell frontend. It uses the
pinned Lean toolchain and its bundled libraries. The Lake manifest contains
no external packages.

```sh
cd proof
lake build
```

From the repository root, run the cross-language check with:

```sh
proof/conformance/check.sh
```

The default run checks **50,000 structured snapshots across 24 families**
and **50,000 additional randomized snapshots**. The runner prints the seed
before generating cases. Rerun with the same counts and seed to reproduce a
case:

```sh
proof/conformance/check.sh 1000 1000 42
proof/conformance/check.sh 0 50000 42
```

The first argument sets the structured count, the second sets the random
count, and the third optionally sets the seed. The random count defaults
to the structured count. The raw random mode independently samples
registries, rules, action and condition trees, observations, updates, and
targets. It includes malformed and conflicting inputs. The grounded random
mode samples the same kinds of structures with registered scopes and
fact or relation sources for prerequisites, so more cases reach the
evaluator. Neither mode selects a template from the 24 structured families.

## Model and proof boundaries

`observe` accepts concrete, in-scope atoms and replaces their Boolean value.
The validator checks the entire forum in categories A–E. The planner builds
action, relation, and defeat dependencies, and schedules them with Kahn's
algorithm. The evaluator records individual contributions and emitted
institutional actions, then resolves each component to its strongest
support. `queryAll` returns defined components with status `T`, `D`, or
`N`. A single-component query can also return `U`. A Duty or Power that
still splits after normalization yields `NonAtomicQuery`.

The Lean model uses ordered finite lists and an explicit contribution
trace. The Haskell implementation maintains indexes, the status map, and
the effective subset incrementally. They are different implementations of
the same snapshot rules. The conformance runner compares observation
updates, complete canonical snapshots, targeted results, and exact
validation diagnostics with payloads. Fixtures cover factual compounds,
wildcards, roles and targets, authority, action production, internal
prerequisites, mixed and defeat-induced cycles, separate and tied joint
support, joint immunity, revival, normalization, and the meat-sale
termination guard.

The conformance run also checks a conflict-freedom certificate on each
successful Lean snapshot. A separate theorem proves what a passing
certificate entails. The opposition and Axiom D results
carry an explicit certificate premise, and the conformance runner
discharges it for the accepted generated snapshots. The proof of
`planned_conflict_blocks_weakest_support` independently shows that the
evaluation step breaks any complete, nonempty planned conflict. A
universal theorem connecting successful preparation and evaluation to
conflict-freedom, and a universal equivalence proof against the Haskell
implementation, remain separate proof obligations.

## Theorems

The inventory covers all 115 theorem declarations in the proof source, including the private insertion lemma. Names are under `HMC` unless a witness namespace is shown. The concrete witness table uses `HMC.Witnesses`. Witness proofs are checked by kernel reduction. [Axiom listings](axioms.txt)

### TDNU operations

| Theorem | What it proves |
| --- | --- |
| [`andTDNU_comm`](HMCProof/Logic.lean#L19) | Swapping two component statuses preserves their legal conjunction. |
| [`andTDNU_assoc`](HMCProof/Logic.lean#L22) | Regrouping three component statuses preserves their legal conjunction. |
| [`andTDNU_idempotent`](HMCProof/Logic.lean#L26) | Conjoining a component status with itself returns the same status. |
| [`support_comm`](HMCProof/Logic.lean#L28) | Swapping two independent rule contributions preserves their combined support. |
| [`support_assoc`](HMCProof/Logic.lean#L32) | Regrouping three independent contributions preserves their combined support. |
| [`support_idempotent`](HMCProof/Logic.lean#L37) | Repeating the same contribution status preserves the combined status. |
| [`support_undefined_left`](HMCProof/Logic.lean#L40) | An undefined left contribution leaves the right contribution as the result. |
| [`support_undefined_right`](HMCProof/Logic.lean#L43) | An undefined right contribution leaves the left contribution as the result. |
| [`conjunction_true_iff`](HMCProof/Logic.lean#L46) | The conjunction is `T` exactly when both components are `T`. |
| [`support_true_iff`](HMCProof/Logic.lean#L50) | Combined support is `T` exactly when at least one contribution is `T`. |
| [`support_undefined_iff`](HMCProof/Logic.lean#L54) | Combined support is `U` exactly when both contributions are `U`. |
| [`false_condition_never_effective`](HMCProof/Logic.lean#L58) | A false condition contributes `N` for either value of the defeat flag. |

### Actions, precedence, observations, and queries

| Theorem | What it proves |
| --- | --- |
| [`action_equivalence_refl`](HMCProof/Properties.lean#L5) | An action is equivalent to itself under canonical normalization. |
| [`action_equivalence_symm`](HMCProof/Properties.lean#L8) | Canonical action equivalence is symmetric. |
| [`action_equivalence_trans`](HMCProof/Properties.lean#L13) | Canonical action equivalence is transitive. |
| [`factual_negation_involutive`](HMCProof/Properties.lean#L19) | Double negation of an action leaves its Boolean occurrence value unchanged. |
| [`factual_deMorgan_joint`](HMCProof/Properties.lean#L23) | Negating a factual joint action agrees with taking the elective of its negated members. |
| [`factual_deMorgan_elective`](HMCProof/Properties.lean#L28) | Negating a factual elective agrees with taking the joint of its negated alternatives. |
| [`precedence_irreflexive`](HMCProof/Properties.lean#L33) | A rule has no strict precedence over itself. |
| [`precedence_asymmetric`](HMCProof/Properties.lean#L36) | If one rule outranks another, the reverse precedence comparison is false. |
| [`lex_superior`](HMCProof/Properties.lean#L48) | A higher source-jurisdiction priority suffices to outrank another rule. |
| [`lex_specialis`](HMCProof/Properties.lean#L52) | At equal source priority, a higher local rule priority suffices to outrank another rule. |
| [`matching_position_scope`](HMCProof/Properties.lean#L57) | Each canonical component preserves the relation kind, ordered parties, and target jurisdiction. |
| [`normalized_relation_jurisdiction`](HMCProof/Properties.lean#L73) | Normalizing a relation preserves its target jurisdiction. |
| [`wildcard_excludes_world`](HMCProof/Properties.lean#L76) | The `Anyone` actor pattern excludes `World`. |
| [`wildcard_matches_concrete_agent`](HMCProof/Properties.lean#L78) | At the matcher boundary, an actor distinct from `World` satisfies the `Anyone` pattern. |
| [`named_actor_exact`](HMCProof/Properties.lean#L82) | An actor pattern distinct from `Anyone` matches exactly by identifier equality. |
| [`wildcard_is_not_an_observed_deed`](HMCProof/Properties.lean#L86) | An atom with actor `Anyone` fails observation-shape validation with `NonConcreteObservation`. |
| [`observation_needs_an_atom`](HMCProof/Properties.lean#L91) | After action scope passes, observation validates the deed's shape before storing it. |
| [`observe_joint_rejected`](HMCProof/Properties.lean#L98) | An in-scope joint action produces `NonAtomicObservation`. |
| [`observe_elective_rejected`](HMCProof/Properties.lean#L103) | An in-scope elective action produces `NonAtomicObservation`. |
| [`observe_negated_rejected`](HMCProof/Properties.lean#L108) | An in-scope negated action produces `NonAtomicObservation`. |
| [`lookup_append_with_later_value`](HMCProof/Properties.lean#L113) | A matching entry in the appended table determines the lookup result. |
| [`observe_reads_back_latest_value`](HMCProof/Properties.lean#L122) | A successful observation reads back the supplied Boolean and preserves the jurisdiction registry. |
| [`status_active_iff`](HMCProof/Properties.lean#L140) | A position aggregates to `T` exactly when its contributions contain an effective entry. |
| [`status_undefined_of_no_contributions`](HMCProof/Properties.lean#L149) | A position absent from every contribution has status `U`. |
| [`queryAll_excludes_undefined`](HMCProof/Properties.lean#L158) | Every entry in a successful public snapshot has status `T`, `D`, or `N`. |
| [`successful_query_requires_validation`](HMCProof/Properties.lean#L175) | A successful targeted query implies successful context validation. |
| [`successful_queryAll_requires_validation`](HMCProof/Properties.lean#L181) | A successful snapshot query implies successful context validation. |
| [`query_agrees_with_snapshot`](HMCProof/Properties.lean#L187) | For a well-scoped single component, the targeted result agrees with its snapshot entry and defaults to `U` when absent. |
| [`non_atomic_query_rejected`](HMCProof/Properties.lean#L193) | After the snapshot and scope checks pass, a target without exactly one canonical component yields `NonAtomicQuery`. |
| [`no_matching_component_is_undefined`](HMCProof/Properties.lean#L205) | A well-scoped single component absent from a successful snapshot returns `U`. |

### Correlatives, exercise, and support provenance

| Theorem | What it proves |
| --- | --- |
| [`claim_duty_correlative`](HMCProof/Jurisprudence.lean#L21) | The claim query equals the corresponding duty query with the parties reversed. |
| [`noRight_privilege_correlative`](HMCProof/Jurisprudence.lean#L26) | The no-right query equals the corresponding privilege query with the parties reversed. |
| [`liability_power_correlative`](HMCProof/Jurisprudence.lean#L31) | The liability query equals the corresponding power query with the parties reversed. |
| [`disability_immunity_correlative`](HMCProof/Jurisprudence.lean#L36) | The disability query equals the corresponding immunity query with the parties reversed. |
| [`hartian_nullity`](HMCProof/Jurisprudence.lean#L48) | The exercise adapter preserves state when a successful power query returns `D`, `N`, or `U`. |
| [`exercisePower_preserves_error`](HMCProof/Jurisprudence.lean#L55) | An invalid power query propagates its validation error through the exercise adapter. |
| [`exercisePower_active_applies_change`](HMCProof/Jurisprudence.lean#L62) | A power query at `T` makes the exercise adapter apply the proposed change. |
| [`no_direct_self_defeat`](HMCProof/Jurisprudence.lean#L68) | A rule is excluded from the list of higher-priority producers that could defeat its own support. |
| [`component_defeater_has_higher_precedence`](HMCProof/Jurisprudence.lean#L73) | A candidate in the higher-priority producer list outranks the subject rule and declares the relevant position. |
| [`mem_insertOrdered`](HMCProof/Jurisprudence.lean#L80) | Private helper showing that ordered insertion adds exactly the inserted value to list membership. |
| [`mem_sortValues`](HMCProof/Jurisprudence.lean#L87) | Sorting preserves membership. |
| [`mem_sortDistinct`](HMCProof/Jurisprudence.lean#L95) | Sorting and deduplication preserve membership. |
| [`table_lookup_none_of_no_key`](HMCProof/Jurisprudence.lean#L99) | Lookup returns `none` when the table contains no entry with that key. |
| [`evaluate_rule_origin`](HMCProof/Jurisprudence.lean#L109) | An evaluation step preserves the provenance of contributions. Each new position comes from the rule being evaluated. |
| [`evaluation_has_no_undeclared_contributions`](HMCProof/Jurisprudence.lean#L125) | Every contribution comes from the initial trace or from a position declared by a scheduled rule. |
| [`public_state_has_no_undeclared_key`](HMCProof/Jurisprudence.lean#L139) | Every position in an evaluated public snapshot is declared by a scheduled rule. |
| [`query_undefined_without_candidate`](HMCProof/Jurisprudence.lean#L157) | A valid single-component query returns `U` when no scheduled rule declares that component. |
| [`ross_shield_duty`](HMCProof/Jurisprudence.lean#L175) | A valid single-component elective Duty without a candidate definition returns `U`. |
| [`ross_shield_power`](HMCProof/Jurisprudence.lean#L185) | A valid single-component elective Power without a candidate definition returns `U`. |

### Defeat, institutional authority, and scheduling

| Theorem | What it proves |
| --- | --- |
| [`defeatSelection_blocks`](HMCProof/DefeatSoundness.lean#L8) | A nonempty fillable conflict loses at least one member through a singleton defeat or a tied defeat. |
| [`planned_conflict_blocks_weakest_support`](HMCProof/DefeatSoundness.lean#L31) | A planned conflict with a nonempty outstanding set supplied entirely by the current rule defeats at least one of those positions. |
| [`direct_opposition_blocks_unique_loser`](HMCProof/DefeatSoundness.lean#L43) | The single outstanding position of a planned conflict is defeated when the rule owns it. |
| [`defeated_support_cannot_supply_an_effective_position`](HMCProof/DefeatSoundness.lean#L54) | A defeated contribution has a status other than `T`. |
| [`inactive_act_does_not_emit`](HMCProof/DefeatSoundness.lean#L57) | An institutional action rule with a false condition leaves the evaluation unchanged. |
| [`active_act_emits_its_deed`](HMCProof/DefeatSoundness.lean#L65) | An institutional action rule with a true condition adds its deed to the emission list. |
| [`authority_forbids_world_actor`](HMCProof/DefeatSoundness.lean#L74) | Authority validation rejects an institutional action performed by `World`. |
| [`authority_forbids_world_grounding`](HMCProof/DefeatSoundness.lean#L81) | Authority validation rejects an institutional action grounded in `World`. |
| [`authority_forbids_wildcard_actor`](HMCProof/DefeatSoundness.lean#L88) | Authority validation rejects an institutional action with actor `Anyone`. |
| [`authority_forbids_commanding_superior`](HMCProof/DefeatSoundness.lean#L95) | Authority validation rejects an institutional action whose actor is a higher-priority registered jurisdiction. |
| [`authority_forbids_acting_in_superior`](HMCProof/DefeatSoundness.lean#L105) | Authority validation rejects an institutional action grounded in a higher-priority registered jurisdiction. |
| [`ready_rule_has_no_remaining_prerequisite`](HMCProof/DefeatSoundness.lean#L123) | A ready rule has no listed prerequisite among the remaining graph vertices. |
| [`kahn_certifies_dependency_order`](HMCProof/DefeatSoundness.lean#L131) | Successful Kahn scheduling admits a trace of valid ready-rule removals. |

### Conflict certificates

| Theorem | What it proves |
| --- | --- |
| [`conflictFree_sound`](HMCProof/Consistency.lean#L10) | A passing certificate rules out full activation of every listed conflict group. |
| [`conflictFree_complete`](HMCProof/Consistency.lean#L20) | If every listed conflict group contains an inactive or absent member, the certificate passes. |
| [`declared_opposition_is_indexed`](HMCProof/Consistency.lean#L33) | An incompatibility of a declared component appears in the planner's conflict groups. |
| [`certified_unordered_pair_exclusive`](HMCProof/Consistency.lean#L40) | A passing certificate excludes simultaneous `T` for two positions whose sorted distinct pair is a listed conflict. |
| [`power_immunity_exclusive`](HMCProof/Consistency.lean#L53) | In a certified snapshot, a declared canonical power and its corresponding immunity cannot both be `T`. |
| [`duty_to_refrain_privilege_exclusive`](HMCProof/Consistency.lean#L64) | In a certified snapshot, a declared privilege and its exact single-component duty to refrain cannot both be `T`. |
| [`certified_opposites_exclusive`](HMCProof/Consistency.lean#L77) | A passing certificate excludes simultaneous `T` for the two members of a listed ordered pair. |
| [`certified_query_opposites_exclusive`](HMCProof/Consistency.lean#L89) | Well-scoped atomic queries for a certified opposing pair cannot both return `T`. |
| [`certified_negative_position_excludes_active_opposite`](HMCProof/Consistency.lean#L111) | In a certified snapshot, the established negative position excludes a `T` answer for its opposing atomic query. |

### Institutional exercise

| Theorem | What it proves |
| --- | --- |
| [`inactive_power_blocks_requested_exercise`](HMCProof/Institutional.lean#L11) | A guard requiring an effective power and a request is false when the power does not have status `T`. |
| [`authorized_exercise_needs_a_request`](HMCProof/Institutional.lean#L18) | The power-exercise guard is false when the factual request is absent. |
| [`hartian_nullity_for_guarded_act`](HMCProof/Institutional.lean#L28) | An institutional action guarded by a power and a request leaves the entire evaluation unchanged when the power lacks `T`. |
| [`authorized_requested_exercise_emits`](HMCProof/Institutional.lean#L39) | An effective power and an observed request cause the guarded action rule to emit its deed. |
| [`Witnesses.immunity_renders_attempted_exercise_inoperative`](HMCProof/Institutional.lean#L52) | In the witness, immunity defeats the power, blocks the attempted deed, and leaves the dependent duty dormant. |
| [`Witnesses.attempted_exercise_without_a_definition_is_rejected`](HMCProof/Institutional.lean#L63) | A guarded exercise whose required power lacks a definition fails with `RequiringUndefinedRelation`. |

### Concrete legal witnesses

| Theorem | What it proves |
| --- | --- |
| [`ross_duty_countermodel`](HMCProof/Witnesses.lean#L30) | A duty over one action leaves the duty over an undefined elective at `U`. |
| [`ross_power_countermodel`](HMCProof/Witnesses.lean#L34) | A power over one action leaves the power over an undefined elective at `U`. |
| [`absence_of_duty_does_not_establish_privilege`](HMCProof/Witnesses.lean#L38) | An empty rule set leaves both the duty and its opposing privilege at `U`. |
| [`absence_of_power_does_not_establish_immunity`](HMCProof/Witnesses.lean#L42) | An empty rule set leaves both the power and its opposing immunity at `U`. |
| [`privilege_joint_non_distributivity`](HMCProof/Witnesses.lean#L46) | An exact joint privilege can be `T` while both component privileges are `U`. |
| [`immunity_elective_non_distributivity`](HMCProof/Witnesses.lean#L51) | An exact elective immunity can be `T` alongside two separate component powers at `T`. |
| [`joint_duty_severs_and_public_query_rejects_bundle`](HMCProof/Witnesses.lean#L57) | The snapshot contains both defined Duty components and a targeted bundle query yields `NonAtomicQuery`. |
| [`joint_power_severs_and_public_query_rejects_bundle`](HMCProof/Witnesses.lean#L63) | The snapshot contains both defined Power components and a targeted bundle query yields `NonAtomicQuery`. |
| [`internal_joint_prerequisite_uses_every_component`](HMCProof/Witnesses.lean#L69) | A joint prerequisite activates its dependent when both components are active and leaves it dormant when one is dormant. |
| [`inconsistent_single_duty_conclusion_rejected`](HMCProof/Witnesses.lean#L76) | Validation rejects one rule that declares a joint duty together with its dual. |
| [`cross_rule_opposite_duties_preempt`](HMCProof/Witnesses.lean#L80) | When separate rules support opposing duties, the higher duty becomes `T` and the lower becomes `D`. |
| [`priority_revival_witness`](HMCProof/Witnesses.lean#L84) | An effective privilege defeats an opposing duty and lets a lower-priority duty revive. |
| [`remedial_duty_does_not_oblige_nonperformance`](HMCProof/Witnesses.lean#L90) | The primary and remedial duties are `T` while the duty to refrain from primary performance is `U`. |
| [`observation_change_can_activate_duty`](HMCProof/Witnesses.lean#L95) | Changing the observed input from false to true changes the conditioned duty from `N` to `T`. |
| [`joint_exclusion_defeats_weakest_support`](HMCProof/Witnesses.lean#L100) | An effective joint exclusion defeats the weaker of two separate component supports. |
| [`joint_exclusion_defeats_tied_components`](HMCProof/Witnesses.lean#L106) | An effective exclusion defeats the conflicting tied components of one joint rule. Independent support can restore one component. |
| [`superior_joint_support_defeats_exclusion`](HMCProof/Witnesses.lean#L114) | Higher-priority support for the joint defeats its lower-priority exclusion. |
| [`dormant_companion_cannot_defeat_a_component`](HMCProof/Witnesses.lean#L119) | A dormant companion leaves the other component active despite the joint exclusion. |
| [`lex_superior_across_sources_witness`](HMCProof/Witnesses.lean#L124) | A court rule defeats a contract rule despite the contract rule's higher local priority. |
| [`power_immunity_witness`](HMCProof/Witnesses.lean#L129) | The active immunity defeats its corresponding power. |
| [`emission_is_visible_to_its_dependents`](HMCProof/Witnesses.lean#L133) | An institutional deed can activate a dependent relation and a downstream power in the same evaluation. |
| [`wildcard_performance_does_not_transfer_liability`](HMCProof/Witnesses.lean#L140) | FedEx's performance satisfies the action prerequisite, `World` does not, and the duty queried against FedEx is `U`. |
| [`wildcard_action_cannot_be_emitted`](HMCProof/Witnesses.lean#L150) | A rule attempting to emit an action with actor `Anyone` is rejected. |
| [`mixed_cycle_diagnostic_excludes_downstream_rules`](HMCProof/Witnesses.lean#L155) | A mixed action and relation cycle reports its cycle members and excludes a rule that only depends on it. |
| [`defeat_edges_can_close_a_cycle`](HMCProof/Witnesses.lean#L160) | An opposing higher-priority rule can close a dependency cycle through its prerequisite. |
| [`termination_needs_an_undefeated_delivery_duty_and_an_unexcused_delay`](HMCProof/Witnesses.lean#L164) | The termination power stays dormant during suspension and for an excused delay, and activates for the tested effective and unexcused case. |

Hartian nullity applies to the exercise adapter and to institutional rules with an explicit power-and-request guard. Autonomous `Act` rules follow their own conditions and the static authority invariant.

## Modules

| Module | Scope |
| --- | --- |
| [Syntax](HMCProof/Syntax.lean), [Logic](HMCProof/Logic.lean), [Actions](HMCProof/Actions.lean) | Data, finite maps, TDNU folds, canonicalization, severability, and factual action semantics |
| [Planning](HMCProof/Planning.lean), [Validation](HMCProof/Validation.lean) | Rule indexing by finite lists, conflicts, acyclic dependency order, and diagnostics |
| [Evaluation](HMCProof/Evaluation.lean) | Contributions, institutional emissions, and the two queries |
| [Properties](HMCProof/Properties.lean), [DefeatSoundness](HMCProof/DefeatSoundness.lean) | Action equality, snapshot agreement, Kahn certificates, authority, and conflict blocking |
| [Jurisprudence](HMCProof/Jurisprudence.lean), [Consistency](HMCProof/Consistency.lean), [Institutional](HMCProof/Institutional.lean) | Correlatives, silence, Ross Shield, certified opposition, and Hartian nullity |
| [Witnesses](HMCProof/Witnesses.lean) | Kernel-checked legal scenarios |

For example, to inspect declarations and their kernel dependencies, use
`lake env lean` from `proof` with a file containing:

```lean
import HMCProof
#print HMC.hartian_nullity_for_guarded_act
#print axioms HMC.hartian_nullity_for_guarded_act
#print axioms HMC.Witnesses.immunity_renders_attempted_exercise_inoperative
```
