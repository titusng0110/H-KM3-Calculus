# H-KM3 syntax, invariants, and mechanisms

This document specifies the current Haskell frontend. It presents the
lawyer-facing notation first and then describes the rules that the
implementation validates and the mechanisms it uses to answer a query.

Contents: [public syntax](#2-public-syntax) ·
[snapshot boundary](#3-one-snapshot-strictly-binary-factual-and-query-boundaries) ·
[observations](#4-factual-observation-mechanism) ·
[action equivalence](#5-action-equivalence-and-normalization) ·
[relation types](#6-the-four-relation-types) ·
[normative logic](#7-normative-values-and-condition-logic) ·
[precedence](#8-source-jurisdictions-and-precedence) ·
[defeat](#9-direct-conflicts-defeat-and-revival) ·
[joint exclusions](#10-joint-exclusions-and-component-defeat) ·
[queries](#11-detachment-how-a-query-is-answered) ·
[invariants](#12-validation-invariants) ·
[dependency graph](#13-dependency-graph-mechanism) ·
[sale example](#15-example-sale-of-goods)

## 1. Base types and identifiers

```text
τ_base ::= Bool | String | Int

Priority       ≜ Int
JurisdictionId ≜ String
Agent          ≜ String
```

An `Agent` identifies a legal actor and has decidable equality:

```text
(=) : Agent × Agent → Bool
```

In Haskell, `Agent` and `JurisdictionId` are type synonyms for `String`, and
`Priority` is an unbounded `Integer`. They are not distinct runtime wrapper
types. There is no built-in list of agents or jurisdictions, and there are no
special positive- or negative-infinity priority values.

## 2. Public syntax

### 2.1 Actions and optional actors

```text
o ∈ OptionAgent ::=
    None
  | Some(a)                          (a : Agent)

α, β ∈ Action ::=
    atom(s, o)                       (s : String, o : OptionAgent)
  | joint(α, β)
  | elective(α, β)
  | negate(α)
```

An atom's name and optional actor are part of its identity. `None` and
`Some(a)` are distinct; no actor is inferred when `None` is used. An atom is
not automatically linked to the holder or counterparty of a relation that
mentions it.

`joint(α, β)` describes both actions. `elective(α, β)` describes an
alternative over the actions. `negate(α)` is the action's dual. These are
**action terms**, not rule conditions or legal relations.

### 2.2 Relation types and conditions

```text
h ∈ HohfeldianType ::=
    Duty
  | Privilege
  | Power
  | Immunity

e ∈ Element ::=
    Always
  | Never
  | requireAction(α)                 (α : Action)
  | requireRelation(q)               (q : JuralRelation)
  | and_K(e₁, e₂)
  | or_K(e₁, e₂)
  | not_M3(e)
```

`requireAction` checks a factual action value in the snapshot.
`requireRelation` asks whether a legal relation is established in that same
snapshot. `and_K`, `or_K`, and `not_M3` combine **conditions**; they do not
create compound actions. `Always` and `Never` are unconditional true and
false conditions.

### 2.3 Records

```text
q ∈ JuralRelation ≜ {
  type         : HohfeldianType,
  action       : Action,
  holder       : Agent,
  counterparty : Agent,
  jurisdiction : JurisdictionId
}

r ∈ Rule ≜ {
  priority   : Priority,
  condition  : Element,
  conclusion : JuralRelation
}

J ∈ Jurisdiction ≜ {
  id       : JurisdictionId,
  priority : Priority,
  rules    : FinSet(Rule)
}
```

A rule's **source jurisdiction** is the jurisdiction whose `rules` set
contains it. Its conclusion's `jurisdiction` is the **target jurisdiction**
where the relation arises. They may differ. Every target jurisdiction named by
a rule conclusion or a `requireRelation` must be registered.

A jurisdiction's rules form a finite set. In Haskell, exact duplicate `Rule`
values collapse into one set member; distinct rules in one jurisdiction may
not share a priority.

### 2.4 Public notation and Haskell names

| Public notation | Haskell |
| --- | --- |
| `None`, `Some(a)` | `Nothing`, `Just a` |
| `atom`, `joint`, `elective`, `negate` | `Atom`, `Joint`, `Elective`, `Negate` |
| `requireAction`, `requireRelation` | `RequireAction`, `RequireRelation` |
| `and_K`, `or_K`, `not_M3` | `AndK`, `OrK`, `NotM3` |
| Relation fields `type`, `action`, `holder`, `counterparty`, `jurisdiction` | `relationType`, `action`, `holder`, `counterparty`, `jurisdiction` |
| Rule fields `priority`, `condition`, `conclusion` | `rulePriority`, `condition`, `conclusion` |
| Jurisdiction fields `id`, `priority`, `rules` | `jurisdictionId`, `jurisdictionPriority`, `rules` |

The four `HohfeldianType` constructors have the same names in both notations.
`Claim`, `NoRight`, `Liability`, and `Disability` are not separate public
constructors in this frontend.

## 3. One snapshot: strictly binary factual and query boundaries

H-KM3 represents **one exact snapshot moment in time**. At that moment, an
observed atomic action has exactly one factual value: **true or false**. A
compound action's factual value is also true or false, computed from its
atoms. A successful relation `query` likewise returns exactly **true or
false**.

There is no factual pending state, latency state, or third value meaning “not
yet.” A false observation means false at the snapshot being evaluated; it does
not mean that the action will never happen. To represent a later moment, the
application supplies a new snapshot with new observations and, if needed, new
jurisdictions or rules. The evaluator does not advance time, remember event
history, or change legal relations as a side effect of querying a power.

The implementation uses an internal three-valued normative domain, explained
in §7. Its `U` means **normative abstention**: no effective rule establishes
or expressly denies the core position. It is not a pending observation, a
third factual action value, or a third successful result from `query`.

### 3.1 Conceptual operations

With the registered jurisdictions and observations understood as the current
runtime context, the successful lawyer-facing operations are:

```text
observe : Action × Bool → Unit
query   : JuralRelation → Bool
```

`observe` accepts **atomic actions only**. A compound or negated action cannot
be observed directly. `query` asks whether the given relation is established in
its target jurisdiction.

These are the successful boundaries. Invalid observation input and invalid
contexts produce explicit errors; an error is neither `false` nor a pending
legal answer.

### 3.2 Haskell operations

The Haskell API passes an immutable context explicitly:

```haskell
emptyContext :: Context
addJurisdiction :: Jurisdiction -> Context -> Context
observe :: Action -> Bool -> Context -> Either ObservationError Context
validate :: Context -> Either ValidationError ()
query :: Context -> JuralRelation -> Either ValidationError Bool
```

Each operation that updates a context returns a new value. Adding a
jurisdiction with an existing ID replaces that jurisdiction in the resulting
context. Observing the same atom again replaces its previous factual value.
Neither operation updates a previously retained context.

`evalElement :: Context -> Element -> Either ValidationError M3` is also
exported for inspecting a condition. `equivalentAction`, the `M3` constructors,
and the `notM3`, `andK`, `orK`, and `condM3` functions are exported as well.

## 4. Factual observation mechanism

Only an atom can be passed to `observe`; otherwise it returns
`NonAtomicObservation`. For every atom appearing inside a `requireAction`
condition in any registered rule, the context must contain an explicit true
or false observation. This includes atoms nested in compound actions and
conditions, including branches that happen to be inactive in the snapshot.
`evalElement` similarly requires the atoms in the standalone condition it
receives.

An atom used only in a rule conclusion, `requireRelation`, or the queried
relation does not require an observation merely because it is mentioned. If a
rule that establishes a required relation has its own `requireAction`, the
atoms in that condition must still be observed. An arbitrary action value that
an application has never supplied to the frontend cannot be discovered by the
frontend.

A missing required observation produces `MissingObservations`; it does **not**
default to false. Once the required atomic observations are present, factual
compound-action values are Boolean:

```text
observed(joint(α, β))    = observed(α) AND observed(β)
observed(elective(α, β)) = observed(α) OR  observed(β)
observed(negate(α))      = NOT observed(α)
```

The connectives above describe how `requireAction` evaluates factual action
terms. They do not turn a duty over an elective action into separate duties.

## 5. Action equivalence and normalization

Before actions are compared for relation matching, the frontend normalizes
them. Both `joint` and `elective` are associative, commutative, and
idempotent. Negation is involutive and obeys De Morgan duality:

```text
joint(α, β)                 ≡ joint(β, α)
joint(joint(α, β), γ)       ≡ joint(α, joint(β, γ))
joint(α, α)                 ≡ α

elective(α, β)              ≡ elective(β, α)
elective(elective(α, β), γ) ≡ elective(α, elective(β, γ))
elective(α, α)              ≡ α

negate(negate(α))           ≡ α
negate(joint(α, β))         ≡ elective(negate(α), negate(β))
negate(elective(α, β))      ≡ joint(negate(α), negate(β))
```

The normalizer pushes negation down to atoms, flattens like operators, sorts
components, and removes duplicate components. `equivalentAction` tests
whether the resulting normalized terms are equal. No general distribution
between `joint` and `elective`, and no inference from a duty over one action
to a duty over an alternative, is added by normalization.

An action term is not equivalent to its own dual under these normalization
rules. This is a property of action-term identity; factual observation and
normative resolution are separate mechanisms.

An affirmative duty or power over a joint action covers its individual joint
components. A component that is itself elective stays an alternative. For
example, a duty over `joint(elective(A, B), C)` covers the elective action and
C; it does not separately establish a duty to do A or a duty to do B.

## 6. The four relation types

Internally, the frontend resolves two kinds of core position: a **conduct**
position based on duty and a **competence** position based on power. The
following table states how a public relation is mapped before rules are
matched. Here `H` is the public holder, `C` is its counterparty, and `J` is
its target jurisdiction.

| Public relation | Core kind | Core action | Core acting party | Core affected party | Rule asserts |
| --- | --- | --- | --- | --- | --- |
| `Duty(α, H, C, J)` | Conduct | `α` | `H` | `C` | affirmative |
| `Privilege(α, H, C, J)` | Conduct | `negate(α)` | `H` | `C` | denial |
| `Power(α, H, C, J)` | Competence | `α` | `H` | `C` | affirmative |
| `Immunity(α, H, C, J)` | Competence | `α` | `C` | `H` | denial |

Thus a privilege to do α is represented as a denial of the holder's duty to
refrain from α. An immunity held by H against C is a denial of C's power over H.
The target jurisdiction remains J in every row. Rules match only when the core
kind, normalized action as applicable, ordered parties, and target
jurisdiction match.

Silence does not by itself establish a privilege or immunity. Likewise, a
negative core result is an express denial, not merely the absence of an
affirmative rule. The Boolean projections are specified in §7.3.

## 7. Normative values and condition logic

### 7.1 Internal three-valued domain

```text
M3 ::= T | F | U
```

For a core position, `T` is an affirmative normative outcome, `F` is an
express negative normative outcome, and `U` is abstention. These values are
internal to normative resolution and condition evaluation; they do not add a
third factual observation or a pending state to `query`.

### 7.2 Connectives

`not_M3` is involutive and leaves abstention unchanged:

| `x` | `not_M3(x)` |
| --- | --- |
| T | F |
| F | T |
| U | U |

`and_K` and `or_K` use the strong Kleene tables:

| `and_K` | T | F | U |
| --- | --- | --- | --- |
| **T** | T | F | U |
| **F** | F | F | F |
| **U** | U | F | U |

| `or_K` | T | F | U |
| --- | --- | --- | --- |
| **T** | T | T | T |
| **F** | T | F | U |
| **U** | T | U | U |

The Haskell function `condM3 condition whenTrue whenFalse` selects
`whenTrue` for T, `whenFalse` for F, and U for U—even if both branches are
equal. It is an exported logic function, not an `Element` constructor in the
public grammar above.

`Always` evaluates to T and `Never` to F. `requireAction` embeds the Boolean
factual action value as T or F. `requireRelation` embeds the **Boolean public
query result** as T or F. Therefore an absent relation makes
`not_M3(requireRelation(q))` T. The current condition grammar has no U-valued
leaf, so an `Element` made only from these constructors evaluates to T or F;
U remains relevant to internal normative detachment and the exported M3
functions.

### 7.3 Boolean query projection

A successful public query tests its normalized core value as follows:

| Core value | `Duty` or `Power` query | Corresponding `Privilege` or `Immunity` query |
| --- | --- | --- |
| T | `true` | `false` |
| F | `false` | `true` |
| U | `false` | `false` |

“Corresponding” means the same core kind, action, ordered parties, and target
after applying the mappings in §6. In particular, the corresponding
privilege uses the dual action, and the corresponding immunity reverses the
public holder and counterparty. U makes both corresponding public queries
false. A `false` public result alone therefore does not tell a caller whether
the core value was F or U.

## 8. Source jurisdictions and precedence

A query for a relation in target jurisdiction J considers rules from **all**
registered source jurisdictions whose conclusions can establish a matching
core position in J. A rule concluding a relation in another target jurisdiction
does not establish that queried relation.

The effective priority of a rule is the lexicographic pair:

```text
(source jurisdiction priority, rule priority)
```

Larger values take precedence. The source jurisdiction priority is compared
first; local rule priority is compared only when the source jurisdiction
priority is equal. For example, a rule of local priority 1 in a source ranked
20 outranks a rule of local priority 100 in a source ranked 10.

Valid contexts require unique jurisdiction priorities across all registered
jurisdictions and unique local rule priorities within each source
jurisdiction. Consequently two distinct rules in a valid context cannot have
the same effective priority, and the local-priority comparison is needed only
between rules from the same source jurisdiction. A rule is identified internally by
`(source jurisdiction ID, rule priority)`; the target jurisdiction is carried
in its conclusion.

## 9. Direct conflicts, defeat, and revival

Direct conflict is scoped to the same core kind, ordered parties, and target
jurisdiction. Within that scope the frontend recognizes:

1. An affirmative and a negative position over the same covered action.
2. Two affirmative **conduct** positions for an action and its dual.

The second case is specific to conduct; the frontend does not declare powers
over an action and its dual to be direct conflicts merely because the actions
are dual. Affirmative joint rules cover their individual joint components for
matching. Negative positions cover their exact normalized core action; an
exact denial of a joint position does not itself assert a denial of either
component.

A rule is effective for a covered action when its condition is T and it is not
defeated for that action. A higher-precedence direct conflicting rule defeats
it only if that higher rule is itself effective at the relevant conflicting
action. The joint-exclusion mechanisms in §10 add the other ways a rule can be
defeated. A defeated rule cannot act as a defeater, so a lower rule can revive
when the rule defeating it is itself defeated. Effectiveness is evaluated for
the relevant component: defeat of one component of a joint rule does not by
itself defeat every other component.

## 10. Joint exclusions and component defeat

A **joint exclusion** is either:

* an exact negative core position over `joint(A, B, ...)`; or
* an affirmative conduct position whose action is the dual of such a joint
  action, such as `Duty(elective(negate(A), negate(B)))`.

An affirmative joint rule can contain an exclusion as one of its components;
the exclusion is evaluated at that component without automatically defeating
unrelated components of the same rule. A negative joint exclusion remains an
exact denial. It does not independently establish a negative position for A
or for B.

Two complementary priority mechanisms are applied within the same core kind,
ordered parties, and target jurisdiction:

1. **Defeating the exclusion.** If every excluded component has an effective
   affirmative supporting rule with precedence strictly higher than the
   exclusion, the exclusion is defeated. Different components can be
   supported by one joint rule or by separate rules, including rules from
   different source jurisdictions. An inactive, defeated, missing, or
   insufficiently ranked supporter cannot supply its component.
2. **Defeating a component.** A rule affirming one excluded component can be
   defeated when a higher-precedence exclusion is itself effective and every
   *other* excluded component has an effective affirmative supporting rule
   with precedence strictly higher than the component rule being considered.
   Those supporting rules need not outrank the exclusion. A supporter may
   cover more than one of the other components.

Both mechanisms use the same lexicographic source-and-local precedence from
§8, and both recursively account for defeat and revival. A joint exclusion
is not distributed into individual negative conclusions merely because its
components are inspected.

For the same parties and target jurisdiction, these examples use one source
jurisdiction, so the displayed local priorities determine precedence:

```text
10: Duty(A)
15: Privilege(negate(joint(A, B)))
20: Duty(B)

query Duty(A)                       = false
query Duty(B)                       = true
query Duty(joint(A, B))             = false
```

The effective exclusion at 15 and effective B at 20 defeat the lower A at 10.
A corresponding affirmative exclusion follows the same component rule:

```text
10: Duty(A)
12: Duty(B)
20: Duty(elective(negate(A), negate(B)))

query Duty(A)                       = false
query Duty(B)                       = true
query Duty(elective(negate(A), negate(B))) = true
```

If the affirmative exclusion instead has priority 5, effective A at 10 and B
at 20 defeat it. An exclusion alone does not defeat A when the other necessary
component has no effective qualifying support.

Components originating from the **same** joint rule have the same priority.
That rule cannot be its own strictly higher-priority supporter for another of
its components. If no other higher-priority support resolves an opposing pair,
and the opposite duties remain established, validation reports
`InconsistentDuties` rather than selecting a component arbitrarily.

## 11. Detachment: how a query is answered

After validation, the frontend normalizes the requested relation (§6) and
resolves its core position:

1. It finds matching rules in the same core-kind, ordered-party, and target
   jurisdiction bucket. Source jurisdictions may differ.
2. It considers matching rules from highest to lowest effective priority,
   taking only rules effective for the queried action (§§9–10).
3. For a non-joint core action, the highest effective matching affirmative
   rule yields T, the highest effective matching denial yields F, and no
   effective match yields U.
4. For a joint core action, an effective **exact denial** is considered first.
   If none applies, the core values of the individual joint components are
   combined with `and_K`. Higher-priority affirmative support for every
   component can defeat the exact denial, as described in §10.
5. The resulting core value is converted into the requested relation's Boolean
   answer using §7.3.

An exact joint denial may remain effective even while the individual component
queries are true—for example, when one or more affirmative supporting rules
rank below that denial. Therefore a false joint query is not always the
Boolean conjunction of the component query answers. Denying a joint core
position does not automatically deny any particular component.

A standalone elective action is matched as an action term. A duty over
`elective(A, B)` is not automatically a duty over A, a duty over B, or a duty
over some larger elective action. An elective action may, however, occur as a
single component of a joint action.

## 12. Validation invariants

A registered context must satisfy all of the following checks before `query`
returns a legal answer. Validation applies to the **whole context**, not only
to the rules apparently relevant to a particular query.

### Invariant 1: unique jurisdiction priorities

All registered jurisdictions must have distinct `jurisdiction.priority`
values, even if their rules do not conflict or a jurisdiction has no rules.
Violation produces:

```text
DuplicateJurisdictionPriority(priority)
```

Registering another jurisdiction with an existing *ID* replaces the earlier
one; it does not create a second entry with that ID.

### Invariant 2: unique local rule priorities

Within each source jurisdiction, distinct rules must have distinct
`rule.priority` values. Different source jurisdictions may use the same
local rule priority because their jurisdiction priorities are distinct.
Violation produces:

```text
DuplicatePriority(sourceJurisdictionId, priority)
```

Together, invariants 1 and 2 make effective priority pairs unique for
distinct rules in a valid context. Priority comparison is therefore strict;
there is no separate conflicting-priority-tie validation pass.

### Invariant 3: registered relation jurisdictions

Every target jurisdiction in a rule's conclusion and in every
`requireRelation` nested in that rule's condition must be registered. The
rule's source and its target may differ. `query` and `evalElement` also check
that the jurisdictions they directly reference exist.

Violation produces:

```text
UnknownJurisdiction(jurisdictionId)
```

### Invariant 4: acyclic extended rule dependencies

The extended rule dependency graph must be acyclic, including across source
jurisdictions. Its vertices are rule IDs `(sourceJurisdictionId, rulePriority)`.
Its edges include all potential relation prerequisites and defeat paths
specified in §13. The check is conservative: it includes all condition
branches and can reject a cycle whose particular rules would not all be active
in the current snapshot. Prerequisite edges deliberately ignore party identity.

Violation produces:

```text
CyclicDependencies(ruleIds)
```

The reported IDs are members of a cyclic strongly connected component; they
are not promised to be an ordered cycle trace.

### Invariant 5: observations for required atomic actions

Every atomic action appearing in a registered rule's `requireAction` must
have an explicit Boolean observation, including atoms in compound actions and
inactive condition branches. The same requirement applies to a standalone
condition passed to `evalElement`. Conclusions, relation prerequisites, and
queries do not themselves impose observation requirements. Violation produces:

```text
MissingObservations(atomicActions)
```

Only an atom can be observed. An attempt to observe another `Action`
constructor produces `NonAtomicObservation(action)` from `observe`; this is
an `ObservationError`, not a `ValidationError`.

### Invariant 6: no simultaneous opposite duties

For the same acting party, affected party, and target jurisdiction, the
frontend checks that a duty for an action and a duty for its dual are not both
established. The notation `Duty(α, A, B, J)` below abbreviates a
`JuralRelation` record with those fields:

```text
NOT (query(Duty(α, A, B, J)) = true
     AND query(Duty(negate(α), A, B, J)) = true)
```

If opposite duties remain after priority and defeat resolution, validation
returns:

```text
InconsistentDuties(duty, oppositeDuty)
```

To make the check finite, the implementation examines duty actions covered
by affirmative conduct rules and their duals, including joint positions that
can arise from their components. A joint rule's components have the same
priority; if an opposing exclusion is effective but no strictly higher-ranked
sibling support resolves the conflict, the context can still be inconsistent.
This invariant is a **duty** consistency check. It does not prohibit powers
for an action and its dual merely because they are dual.

### Validation order and errors

`validate` checks jurisdiction priority uniqueness, local priority uniqueness,
rule relation-jurisdiction references, dependency acyclicity, required
observations, and then duty consistency, in that order. It reports an error
rather than returning all errors at once. `query` runs this validation before
checking its own target jurisdiction and returning a Boolean answer;
`evalElement` validates first and then checks the references and observations
in the supplied standalone condition.

## 13. Dependency graph mechanism

The graph is used to reject rule dependencies that could make evaluation
circular. It is built from the registered rules and potential relationships,
not only from the rules that happen to be effective in the current snapshot.
For a dependent rule, the graph can include edges to:

1. **Relation prerequisites.** Rules that can contribute to a
   `requireRelation` in any branch of its condition. Matching checks the
   normalized core kind, target jurisdiction, and the queried action or joint
   component, but deliberately ignores the parties. This is a conservative
   structural check, not the party-sensitive query result.
2. **Direct defeaters.** Higher-precedence rules in the same core kind,
   ordered-party, and target-jurisdiction scope that can directly conflict
   with the dependent rule.
3. **Potential defeaters of a joint exclusion.** Higher-precedence affirmative
   component rules, when the available higher-precedence rules can potentially
   cover every component of that exclusion.
4. **Potential component-defeat paths.** A higher-precedence joint exclusion
   and the potential higher-precedence supporting rules for every other
   component, when those supporters can structurally be supplied. This covers
   the dependencies needed by the component-defeat mechanism in §10.

Rule conditions and the current observations determine effectiveness at
runtime, but they are not used to prune the structural graph. Strongly
connected component detection rejects both self-dependencies and longer
cycles. Because prerequisite matching ignores parties and all branches are
included, graph validation can reject a context even if a particular snapshot
would not traverse every potential edge.

## 14. Indexes and operational limits

The frontend builds two indexes for a validation or query:

* A party bucket keyed by core relation kind, acting party, affected party,
  and target jurisdiction, for conflict, defeat, and relation matching.
* A prerequisite index keyed by core relation kind, target jurisdiction, and
  covered normalized action. It intentionally omits parties, consistent with
  invariant 4.

The indexes avoid comparisons across unrelated rules and are reused during a
query. A large shared bucket can still require many comparisons, and grouped
component defeat and the separate consistency check can require additional
work. There is no fixed (O(N^2)) bound stated here for the complete current
evaluator.

The notation in this document is the public-facing specification; the current
frontend provides the corresponding Haskell data constructors and functions.
It does not include a parser for the notation in the examples.

## 15. Example: sale of goods

The sale contract provides for delivery, inspection after delivery, a power to reject following inspection, and payment after delivery and acceptance.

```text
seller : Agent
buyer  : Agent

delivery   = atom("deliver-goods", Some(seller))
inspection = atom("inspect-goods", Some(buyer))
acceptance = atom("accept-goods", Some(buyer))
rejection  = atom("reject-goods", Some(buyer))
payment    = atom("pay-price", Some(buyer))
```

The contract is represented by the following jurisdiction:

```text
saleContract = Jurisdiction {
  id       = "sale-contract",
  priority = 1,

  rules = {

    -- The seller owes delivery to the buyer.

    Rule {
      priority  = 10,
      condition = Always,

      conclusion = JuralRelation {
        type         = Duty,
        action       = delivery,
        holder       = seller,
        counterparty = buyer,
        jurisdiction = "sale-contract"
      }
    },

    -- Once delivery has occurred, the buyer may inspect.

    Rule {
      priority  = 20,
      condition = requireAction(delivery),

      conclusion = JuralRelation {
        type         = Privilege,
        action       = inspection,
        holder       = buyer,
        counterparty = seller,
        jurisdiction = "sale-contract"
      }
    },

    -- Once delivery and inspection have occurred,
    -- the buyer has the power to reject.

    Rule {
      priority = 30,

      condition = and_K(
        requireAction(delivery),
        requireAction(inspection)
      ),

      conclusion = JuralRelation {
        type         = Power,
        action       = rejection,
        holder       = buyer,
        counterparty = seller,
        jurisdiction = "sale-contract"
      }
    },

    -- Once delivery and acceptance have occurred,
    -- the buyer owes payment to the seller.

    Rule {
      priority = 40,

      condition = and_K(
        requireAction(delivery),
        requireAction(acceptance)
      ),

      conclusion = JuralRelation {
        type         = Duty,
        action       = payment,
        holder       = buyer,
        counterparty = seller,
        jurisdiction = "sale-contract"
      }
    }
  }
}
```

Register `saleContract` in the context. At runtime, the application supplies the factual observations:

```text
observe(delivery, true)
observe(inspection, true)
observe(acceptance, false)
observe(rejection, false)
observe(payment, false)
```

The rejection and payment observations are allowed but not required here: neither atom appears inside a `requireAction` condition.

The buyer’s rejection power can then be queried:

```text
query(JuralRelation {
  type         = Power,
  action       = rejection,
  holder       = buyer,
  counterparty = seller,
  jurisdiction = "sale-contract"
})
```

```text
Result: true
```

Delivery and inspection have both occurred, so the rejection-power rule applies.
Payment is not established as owed in this snapshot because acceptance was
observed as false.

## 16. Running the Haskell frontend

From the repository root, with GHC installed:

```sh
runghc -ifrontend/src frontend/example/Main.hs
runghc -ifrontend/src frontend/test/Main.hs
```

With Cabal, run `cabal run sale-example` and `cabal test` from `frontend`. The
example supplies only the three observations used by `requireAction` and
prints true for the delivery duty, inspection privilege, and rejection power,
and false for the payment duty. See [the implementation](src/HKM3.hs), [the
executable example](example/Main.hs), and [the regression tests](test/Main.hs).
