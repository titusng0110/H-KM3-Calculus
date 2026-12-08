# H-KM3 Lean 4 model

This directory contains the Lean 4 model of the H-KM3 Haskell frontend. It
uses Lean's bundled `Std` library and has no external package dependencies.
The [frontend README](../frontend/README.md) describes the public syntax and
evaluation mechanisms.

```sh
cd proof
lake build
```

The default build checks the library, theorems, and regression examples. The
Lean toolchain is pinned in `lean-toolchain`.

## Theorem inventory

All declarations below are in the `HKM3` namespace. Their Lean statements
are authoritative about their hypotheses and conclusions. A **general
theorem** holds under its stated assumptions; a **witness** establishes a
specific example and does not by itself establish a universal law.

### Ross's paradox and the competence analogue

| Declaration | Proved result |
| --- | --- |
| `ross_duty_countermodel` | There is a context in which a duty to perform A is established but a duty over `elective(A, B)` is not. |
| `ross_power_countermodel` | There is an analogous context for power. |
| `ross_shield_duty`, `ross_shield_power` | If the original relation is established and the normalized elective relation is non-joint and has no matching rule, the elective query is false. The context must be successfully prepared and the jurisdiction registered. |
| `no_matching_nonjoint_detaches_unknown` | A non-joint core relation with no matching rule detaches to U. |
| `unmatched_affirmative_query_false` | Under successful preparation and a registered target, that abstention makes the corresponding affirmative public query false. |

The existential witnesses show that the inference from A to the elective
action is not universally valid. They do not say that a rule can never
establish a duty or power over an elective action.

### Hohfeldian correlatives and opposites

The four primitive relations use the frontend's `query`. `claimQuery`,
`noRightQuery`, `liabilityQuery`, and `disabilityQuery` are derived convenience
definitions with the corresponding parties reversed; they do not add public
relation constructors.

| Declaration | Proved result |
| --- | --- |
| `claim_duty_correlative` | A claim query equals the corresponding duty query. |
| `noRight_privilege_correlative` | A no-right query equals the corresponding privilege query. |
| `liability_power_correlative` | A liability query equals the corresponding power query. |
| `disability_immunity_correlative` | A disability query equals the corresponding immunity query. |
| `power_immunity_exclusive` | A power and the corresponding immunity cannot both return `true`. |
| `duty_to_refrain_privilege_exclusive` | A duty to refrain and the corresponding privilege to act cannot both return `true`. |
| `immunity_excludes_power` | An established immunity makes the corresponding power query return `false`. |
| `privilege_excludes_duty_to_refrain` | An established privilege makes the corresponding duty-to-refrain query return `false`. |
| `claim_to_refrain_and_privilege_to_act_exclusive` | The corresponding claim and privilege cannot both return `true`. |
| `liability_disability_exclusive` | The corresponding liability and disability cannot both return `true`. |
| `absence_of_duty_does_not_establish_privilege` | A concrete context has neither an established duty to refrain nor the corresponding privilege. |
| `absence_of_power_does_not_establish_immunity` | A concrete context has neither an established power nor the corresponding immunity. |

The four correlative equalities are **definitional**, including when the
underlying query returns an error. The opposite-position results do not claim
that one side must be true: normative abstention can make both Boolean query
results false.

The general helper theorems `relationHolds_opposites_exclusive`,
`query_opposites_exclusive`, `relationHolds_negative_implies_positive_false`,
and `query_negative_implies_positive_false` state these results for two
relations with the same normalized core key and opposite polarities.
`normalized_relation_jurisdiction` proves that normalization preserves the
target jurisdiction.

### Hartian institutional nullity

`exercisePower` is an **explicit derived adapter**: it accepts a proposed
state change and applies it only when the power query returns `true`.
`hartian_nullity` proves that the adapter returns the original state when the
power query returns `false`. `exercisePower_preserves_error` proves that an
evaluation error remains an error.

These results concern the guarded adapter. The frontend's `query` itself is a
snapshot query and does not perform a state transition.

### Priority, scope, and legal-reasoning witnesses

| Declaration | Proved result |
| --- | --- |
| `lex_superior` | Higher source-jurisdiction priority outranks any local rule priority. |
| `lex_specialis` | At equal source priority, the higher local rule priority prevails. |
| `precedence_irreflexive`, `precedence_asymmetric` | The implemented precedence relation is strict. |
| `no_direct_self_defeat` | A rule cannot be its own higher-precedence direct defeater. |
| `matching_position_scope` | A matching position has the same core kind, ordered parties, and target jurisdiction as the requested core relation. |
| `priority_revival_witness` | A concrete context has an effective duty after a contrary duty is defeated. |
| `remedial_duty_does_not_oblige_nonperformance` | A concrete context observes nonperformance, establishes both a primary duty and a distinct remedial duty, and does not establish a duty to refrain from the primary action. |
| `observation_change_can_activate_duty` | Two concrete snapshots with the same jurisdiction registry and different Boolean observations give different answers to a conditional duty query. |

The revival and remedial-duty results are concrete witnesses, not universal
claims about every possible rule system. `matching_position_scope` concerns
relation matching; structural prerequisite dependency checks deliberately
ignore parties and can be more conservative.

### Duty consistency

`checked_duty_candidates_consistent` proves that a successful consistency
scan excludes simultaneous T-valued outcomes for each key in the scanned
list. `axiomD_for_scanned_candidate` applies that result to the validator's
candidate set. `prepared_consistency` establishes that successful preparation
includes a successful consistency scan, and `affirmative_query_true_core`
connects a true affirmative query to its T-valued core result.

`axiomD_for_scanned_public_duty` combines these results for a public duty whose
normalized key is in the scanned candidate set. **Candidate membership is an
explicit assumption**; there is not yet a general theorem establishing the
corresponding result for every possible public duty query without that
assumption. `inconsistent_opposite_duties_rejected` proves a concrete example
where validation returns `inconsistentDuties`.

### Joint and elective countermodels

| Declaration | Proved witness |
| --- | --- |
| `privilege_joint_non_distributivity` | A joint privilege is established while neither component privilege is established. |
| `immunity_elective_non_distributivity` | An elective immunity is established alongside powers over both components. |
| `joint_duty_product_countermodel` | Both component duties are true while the joint duty is false. |
| `joint_power_product_countermodel` | Both component powers are true while the joint power is false. |

The joint-query witnesses use an exact joint denial; they should not be read
as claims that a joint query always differs from the component results.

### Logical foundations and boundaries

| Declarations | Proved result |
| --- | --- |
| `notM3_involution`, `deMorgan_and`, `deMorgan_or` | M3 negation is involutive and satisfies the stated De Morgan laws. |
| `andK_comm`, `orK_comm`, `andK_assoc`, `orK_assoc` | The Kleene connectives are commutative and associative. |
| `condM3_abstains` | `condM3` returns U when its condition is U. |
| `core_affirmation_and_denial_disjoint` | One core value cannot be both T and F. |
| `abstention_has_no_positive_or_negative_projection` | U establishes neither the positive nor the negative projection. |
| `action_equivalence_refl`, `action_equivalence_symm`, `action_equivalence_trans` | The implemented normalized-action equality is an equivalence relation. |
| `observe_joint_rejected`, `observe_elective_rejected`, `observe_negated_rejected` | A compound or negated action is rejected at the observation input boundary. |
| `successful_query_requires_validation` | A successful query requires successful context validation. |

The action-equivalence results concern equality of the implemented normalized
terms; they do not separately establish every intended action-algebra law.

### Checking the declarations

The general results are in [Jurisprudence.lean](HKM3Proof/Jurisprudence.lean),
[Proofs.lean](HKM3Proof/Proofs.lean), and [Logic.lean](HKM3Proof/Logic.lean).
The concrete witnesses are in [Examples.lean](HKM3Proof/Examples.lean) and use
`decide +kernel`.

To inspect a declaration and its axioms, create a Lean file containing, for
example:

```lean
import HKM3Proof
#print HKM3.ross_duty_countermodel
#print axioms HKM3.ross_duty_countermodel
#print HKM3.hartian_nullity
#print axioms HKM3.hartian_nullity
```

Run it with `lake env lean` from `proof`. The declarations use Lean's standard
axioms where applicable; they do not depend on `sorryAx` or a native-decision
axiom. Different theorems use different subsets of the standard axioms, so
inspect the particular declaration being cited.

## Evaluation and verification boundary

The frontend's recursive rule evaluation is represented here by evaluating
rules in dependency order and caching each rule's effectiveness for its
covered actions. A cache lookup that is unexpectedly unavailable produces
`ValidationError.unavailableDependency`; it is not treated as a false legal
answer. This defensive internal error is an additional Lean-model diagnostic
and is not a constructor of the Haskell `ValidationError` type.

The included theorems establish the properties stated in their declarations;
they do not establish full semantic equivalence between the Lean and Haskell
implementations or prove that the defensive diagnostic is unreachable. The
dependency-order traversal and caching have their own performance
characteristics, and the finite checks do not establish a complexity bound
for the complete evaluator.

## Modules

- [Syntax.lean](HKM3Proof/Syntax.lean): actions, relations, rules, finite rule
  sets, jurisdictions, snapshots, and atomic observations.
- [Logic.lean](HKM3Proof/Logic.lean): M3 connectives and algebraic theorems.
- [Action.lean](HKM3Proof/Action.lean): action normalization and equivalence.
- [Norms.lean](HKM3Proof/Norms.lean): relation normalization, priority,
  direct conflicts, and joint exclusions.
- [Index.lean](HKM3Proof/Index.lean): rule indexes and dependency edges.
- [Validation.lean](HKM3Proof/Validation.lean): structural validation.
- [Evaluator.lean](HKM3Proof/Evaluator.lean): effectiveness, consistency,
  and queries.
- [Proofs.lean](HKM3Proof/Proofs.lean): foundational theorems.
- [Jurisprudence.lean](HKM3Proof/Jurisprudence.lean): derived queries and
  general jurisprudential theorems.
- [Examples.lean](HKM3Proof/Examples.lean): concrete proved witnesses.
- [Tests.lean](HKM3Proof/Tests.lean): executable regression checks.

## Cross-language check

With GHC installed, run from the repository root:

```sh
proof/conformance/check.sh
```

The check compares 20,000 query results across 5,000 deterministically
generated contexts. Errors are compared by constructor category, not by their
payloads. This is a finite differential check, not a general equivalence
proof.
