# HMC syntax, invariants, and evaluation

HMC evaluates the legal state of a forum at one clock tick. The input is a
registry of jurisdictions and an observation register of Boolean facts. Rules
can establish Hohfeldian relations or emit institutional actions. The
evaluator validates the whole forum, resolves dependencies and exceptions,
and assigns TDNU statuses to its defined relations.

## Contents

- [Base types and identifiers](#base-types-and-identifiers)
- [Public syntax](#public-syntax)
- [Snapshot and query boundary](#snapshot-and-query-boundary)
- [Facts, observations, and institutional actions](#facts-observations-and-institutional-actions)
- [Action equivalence and severability](#action-equivalence-and-severability)
- [Hohfeldian relations and opposites](#hohfeldian-relations-and-opposites)
- [TDNU and Boolean conditions](#tdnu-and-boolean-conditions)
- [Source jurisdictions and precedence](#source-jurisdictions-and-precedence)
- [Direct defeat and revival](#direct-defeat-and-revival)
- [Joint exclusions and component defeat](#joint-exclusions-and-component-defeat)
- [How queries are evaluated](#how-queries-are-evaluated)
- [Validation invariants](#validation-invariants)
- [Dependency graph and evaluation order](#dependency-graph-and-evaluation-order)
- [Indexes and operational limits](#indexes-and-operational-limits)
- [Running the frontend](#running-the-frontend)

## Base types and identifiers

```haskell
type Agent          = String
type JurisdictionId = String
type Priority       = Integer
type RuleId         = (JurisdictionId, Priority)

world, anyone :: Agent
world  = "World"
anyone = "Anyone"
```

`Agent` and `JurisdictionId` are type synonyms. The role of a string comes
from its field and the surrounding rule. Identifiers use ordinary
case-sensitive string equality. Priorities are unbounded integers, including
zero and negative values. Higher numbers have higher precedence.

| Identifier | Meaning in an actor field | Meaning in a grounding field |
| --- | --- | --- |
| `world` | Nature, such as a storm | Brute physical reality |
| `anyone` | A pattern allowing any concrete person or jurisdiction | The ordinary registry lookup applies to grounding strings other than `world` |
| A named identifier | That person, organization, or jurisdiction | The named registered jurisdiction |

Actor and grounding are independent. `Atom "deliver" "FedEx" world` is a
physical act by FedEx, `Atom "storm" world world` is a physical event caused
by nature, and `Atom "record-delivery" "sale-contract" "sale-contract"` is
a deed grounded in the contract's institutional order. A relation has a
separate field for the target jurisdiction where the position arises.

## Public syntax

### Action terms and conditions

The following grammar uses the Haskell constructor names. Lowercase names
stand for arguments.

```text
Action       ::= Atom name actor grounding
               | Joint Action Action
               | Elective Action Action
               | Negate Action

HohfeldianType ::= Duty | Privilege | Power | Immunity

Element      ::= Always
               | Never
               | RequireAction Action
               | RequireRelation JuralRelation
               | And Element Element
               | Or Element Element
               | Not Element

Conclusion   ::= Rel JuralRelation
               | Act Action
```

The action constructors describe conduct. `Joint A B` describes A and B
together. `Elective A B` describes an alternative. `Negate A` is the dual
of the action. The condition constructors operate on Boolean tests. For
example, `Not (RequireAction A)` tests for nonperformance. A `Rel`
conclusion with `relationType = Duty` and `action = Negate A` imposes a
duty to refrain.

### Relation, rule, and context records

| Record | Fields and types |
| --- | --- |
| `JuralRelation` | `relationType :: HohfeldianType`, `action :: Action`, `holder :: Agent`, `counterparty :: Agent`, `jurisdiction :: JurisdictionId` |
| `Rule` | `rulePriority :: Priority`, `condition :: Element`, `conclusion :: Conclusion` |
| `Jurisdiction` | `jurisdictionId :: JurisdictionId`, `jurisdictionPriority :: Priority`, `rules :: Set Rule` |
| `Context` | `jurisdictionRegistry :: Map JurisdictionId Jurisdiction`, `observations :: Map Action Bool` |
| `LegalState` | A type synonym for `Map JuralRelation TDNU` |

A rule's **source jurisdiction** owns the rule set. The **target
jurisdiction** of a relational conclusion is the value of that relation's
`jurisdiction` field. An institutional action carries its own grounding
instead. The source jurisdiction determines the rule's place in the
precedence order. The relation target and the action grounding identify
where the respective legal position and deed arise.

A `Rel` conclusion declares a legal position. An `Act` conclusion produces
a discrete institutional fact when its condition is true. A jurisdiction's
rules form a set, so two identical Haskell `Rule` values collapse into one
member. Distinct rules in that set must have distinct local priorities.

## Snapshot and query boundary

### Public operations

```haskell
observe  :: Action -> Bool -> Context -> Either ValidationError Context
validate :: Context -> Either ValidationError ()
queryAll :: Context -> Either ValidationError LegalState
query    :: Context -> JuralRelation -> Either ValidationError TDNU
```

`observe`, `queryAll`, and `query` are available from `HMC.Query`.
`validate` is available from `HMC.Invariants` for callers that want to
check a forum explicitly. Both query functions already run validation.

- `observe deed value context` records a concrete Boolean fact and returns a
  new context. Recording the same atom again replaces its value in the
  returned context. Applications can supply observations incrementally.
- `queryAll context` is the snapshot query. Each map key is one canonical,
  defined relation component and each value is `T`, `D`, or `N`. Joint
  duties and powers contribute their severable components. Privileges,
  immunities, and elective components retain their whole canonical action.
- `query context relation` returns `T`, `D`, `N`, or `U` for a single
  canonical relation component. A target that still splits after
  normalization produces `Left (NonAtomicQuery relation)`. A legal
  jurisdiction reference with no defining rule for the requested component
  produces `Right U`.

A returned `Left` identifies an invalid input, forum, or query target.
`Right N` identifies a defined relation with dormant supporting rules.
`Right U` identifies normative silence for the requested component.
The snapshot has keys for all defined components, including the dormant
and defeated ones. Looking up an absent canonical key is equivalent to a
successful single-component query returning `U`.

### Time and the two state domains

A context describes one tick. An observed atom and every Boolean condition
have two possible truth values during that tick. A false observation records
that the deed did not occur in this snapshot. A relation query has four
possible normative outcomes, described under
[TDNU and Boolean conditions](#tdnu-and-boolean-conditions).

Institutional deeds can become true earlier in the evaluation of the same
tick and activate downstream rules. The evaluator calculates this in
dependency order from the context. Each query is a pure computation and
neither query modifies the observation register. An application supplies a
new context when it wants to evaluate later facts or a different set of
rules. A `Power` describes legal competence. A rule with an `Act`
conclusion describes an institutional deed that can actually be emitted.

## Facts, observations, and institutional actions

### Concrete observations and static input coverage

An observation key is a literal `Atom` with a concrete actor. A natural
event may use `world` as its actor. A physical atom uses `world` as its
grounding. Every other grounding must be registered. `observe` checks
the supplied action's grounding and shape before inserting it. Construction
of the observation map directly is also supported, and whole-context
validation applies the same checks to those entries.

For each atom appearing in a `RequireAction` condition, the validator checks
that the forum can supply the fact. For a named actor, coverage requires
either the exact observation key or a rule with an exact matching
`Act` conclusion. An explicit observation of `False` supplies coverage.
A dormant producer also supplies static coverage, since it defines who
computes the fact. An atom mentioned only as the conduct of a relation
conclusion, prerequisite, or query creates no observation requirement by
itself.

A missing required input produces `MissingObservations`. Coverage is
checked in every branch of every registered rule. For example,
`Or Always (RequireAction A)` still requires a source for A. Once the
context validates, Boolean evaluation can short-circuit the right branch.

### Existential actor patterns

`anyone` can appear in an action inside a `RequireAction` condition or a
relation. The fact matcher first checks the deed name and grounding, then
matches the actor directionally.

```haskell
matchesAgent patternAgent actual
  | patternAgent == anyone && actual /= world = True
  | otherwise = patternAgent == actual
```

The `actual` argument comes from concrete observations or emitted deeds.
`Anyone` is invalid as the actor of either kind of fact and is also
invalid in a relation's holder or counterparty field.

For `RequireAction (Atom name anyone grounding)`, static coverage asks
whether an observation or institutional producer exists for that **name and
grounding**. At runtime the condition is true when at least one matching
concrete actor's fact is true. For example, with
`Atom "deliver_wheat" "FedEx" world` observed as true, the wildcard
condition for wheat delivered in physical reality holds. A feed containing
only a wheat delivery attributed to `world` supplies coverage and makes
the wildcard condition false. With no input for wheat delivery in that
grounding at all, validation reports the missing wildcard atom. An
observation in another grounding supplies a different fact.

In a relation, the wildcard describes delegable conduct. For example,
the following relation holds Alice liable for delivery while allowing
FedEx to perform it.

```haskell
JuralRelation Duty
  (Atom "deliver_wheat" anyone world) "Alice" "Buyer" "sale-contract"
```

A rule can test performance with `RequireAction (action deliveryDuty)`.
Alice remains the holder. A query for the legal duty that specifically
requires FedEx's performance is a different relation from Alice's duty over
delegable performance. The action pattern is part of the exact normative
key and the factual matcher applies when an action condition is evaluated.
Each wildcard atom is an independent existential test. For example,
`Joint (Atom "pack" anyone world) (Atom "ship" anyone world)` can be
satisfied by a packer and a different shipper.

### Institutional producers

An `Act` rule emits an atom if its condition holds. Several rules may
produce the same atom. Any triggered producer suffices to make it true,
and the evaluator records the deed once for the tick. If every producer
is dormant, the deed evaluates to false. All potential matching producers
are dependencies of a rule that reads the deed, including producers
matched by an `anyone` pattern.

A fact has one source of truth, either the observation register or the
institutional producers. The same exact atom in both is
`ContentiousObservation`, even if the supplied observation is false or
the producer's condition is `Never`. A foreign institutional deed can be
observed when its grounding is registered and the forum contains no
producer for that exact deed. This lets the caller supply, for example,
a foreign judgment as input without importing rules that generate it.

The actor and grounding of a proposed institutional action must fall
within the source jurisdiction's authority. The full authority test is
listed under [Category E](#category-e-institutional-authority).

### Compound factual action values

Once the atoms can be supplied, compound factual action tests use ordinary
Boolean connectives.

```text
occurred(Joint A B)    = occurred(A) AND occurred(B)
occurred(Elective A B) = occurred(A) OR occurred(B)
occurred(Negate A)     = NOT occurred(A)
```

In particular, negating a wildcard atom negates its existential test. It is
true when there is an adequate input feed and no matching concrete actor
performed the deed. The factual disjunction for `Elective` is separate
from the legal rules for an obligation or power over a choice.

## Action equivalence and severability

### Canonical form

Both `Joint` and `Elective` obey associativity, commutativity, and
idempotence. Negation is involutive and obeys De Morgan duality.

```text
Joint A B                  ≡ Joint B A
Joint (Joint A B) C        ≡ Joint A (Joint B C)
Joint A A                  ≡ A

Elective A B               ≡ Elective B A
Elective (Elective A B) C  ≡ Elective A (Elective B C)
Elective A A               ≡ A

Negate (Negate A)          ≡ A
Negate (Joint A B)         ≡ Elective (Negate A) (Negate B)
Negate (Elective A B)      ≡ Joint (Negate A) (Negate B)
```

`normalizeAction` pushes negation to atoms, flattens each run of the same
operator, sorts its components using the action ordering, removes
duplicates, and rebuilds the term. A relation's canonical form applies
this process to the action while preserving its type, parties, and target.
These equations define the implemented normalization. General distributive
or Boolean satisfiability reasoning is outside this action identity check.
In particular, the name, actor, and grounding of a canonical atom remain
part of its identity.

### Smallest legal components

| Canonical relation | Components |
| --- | --- |
| `Duty (Joint A B ...)` | One duty for each top-level joint component |
| `Power (Joint A B ...)` | One power for each top-level joint component |
| `Duty (Elective A B)` or `Power (Elective A B)` | One relation over the whole alternative |
| `Privilege A` or `Immunity A` | One exact relation over the whole canonical action |
| A duty or power over an atom or its negation | One relation over that action |

For example, `Duty (Joint (Elective A B) C)` contributes
`Duty (Elective A B)` and `Duty C`. Each can be queried on its own.
`Duty A` as the sole definition leaves `Duty (Elective A B)` at `U`.
This is the Ross Shield. Factual satisfaction of a choice and legal
detachment of its components are different operations.

Normalization runs before severability is checked. Thus
`Duty (Joint A A)` has the single canonical component `Duty A`, while
`Duty (Negate (Elective A B))` is a joint duty to refrain from A and B
and splits if the two terms are distinct. The same normalization applies to
the action of `Privilege (Joint A B)`, which remains a single legal
position. Its canonical action may be syntactically compound and still be
a valid single-component query.

## Hohfeldian relations and opposites

A component is identified by its relation type, canonical action, holder,
counterparty, and target jurisdiction. Matching a definition requires the
same component. A rule from another source can support it if the rule's
conclusion names the same target and parties.

The table describes legal opposition. `H` is the holder, `C` the
counterparty, and `J` the target in the left column. The opposite action
is normalized before the evaluator checks its components.

| Position | Opposing position | Effect on scope |
| --- | --- | --- |
| `Duty(A, H, C, J)` | `Duty(Negate A, H, C, J)` | Opposite conduct for the same parties |
| `Privilege(A, H, C, J)` | `Duty(Negate A, H, C, J)` | The privilege denies the holder's duty to refrain |
| `Power(A, H, C, J)` | `Immunity(A, C, H, J)` | The immunity holder is the party affected by the opposed power |
| `Immunity(A, H, C, J)` | `Power(A, C, H, J)` | The power belongs to the immunity holder's counterparty |

The privilege that opposes `Duty(A, H, C, J)` is accordingly
`Privilege(Negate A, H, C, J)`. Privilege keeps the parties in order.
Immunity reverses them when identifying the opposed power. The target
jurisdiction stays fixed in both cases. Powers over A and its dual can
coexist if both are defined and active, since the direct opposition between
dual actions applies to duties.

These positions require their own definitions. In an empty forum with the
relevant target registered, `Duty A` and `Privilege (Negate A)` both
return `U`. If the only defining rule concludes that privilege, the
privilege can return `T` while the duty still returns `U`. The duty
returns `D` only if a rule actually triggers for the duty and all its
triggered support is defeated. This distinguishes express privilege,
defeat of an existing duty, and legal silence.

## TDNU and Boolean conditions

### Assigning a relation status

| Value | Legal meaning | How the evaluator obtains it |
| --- | --- | --- |
| `T` | Active or vested | At least one defining rule triggers and is undefeated for the component |
| `D` | Defeated or excused | One or more defining rules trigger and every triggered supporter is defeated for the component |
| `N` | Dormant | There is at least one defining rule and every defining condition is false |
| `U` | Undefined | No rule defines that canonical component in the forum |

A single relational rule contributes `N` to each component if its
condition is false. With a true condition it contributes `D` to
defeated components and `T` to its other components. The evaluator combines
contributions by taking the first available value in the order
`T, D, N, U`. An undefeated supporter establishes the position even
when another rule for it is dormant. Where every triggered supporter loses,
the position remains `D` even if another defining rule is dormant.
A `Rel` rule contributes only to the positions it declares.
Opposition can defeat an existing position and never supplies its defining
rule.

### Joint prerequisite aggregation

For a severable internal relation prerequisite, the component states are
combined with `andTDNU`. Read the table by row and column.

| `andTDNU` | T | D | N | U |
| --- | --- | --- | --- | --- |
| **T** | T | D | N | U |
| **D** | D | D | N | U |
| **N** | N | N | N | U |
| **U** | U | U | U | U |

The dominance order for conjunction is `U, N, D, T`. An undefined member
makes the bundle undefined. Once every member is defined, a dormant member
makes it dormant. With every member triggered, a defeated member makes it
defeated. Every component must be active for the conjunction to be `T`.
This operation is distinct from combining several rules that support the
same component. In a valid `RequireRelation`, the static definition check
already supplies every component, so the internal fold sees `T`, `D`,
or `N` for each.

### Conditions

`Always` and `Never` are Boolean constants. `RequireAction` uses the
Boolean truth of the action at the current tick. `RequireRelation q` is
true exactly when the canonical relation, or its internal joint
conjunction, is `T`. As a result, `Not (RequireRelation q)` can be true
when q is dormant or defeated. A reference to a completely undefined
position fails validation, including when the reference is under `Not`.
The Boolean `And`, `Or`, and `Not` combine tests. They differ from
`andTDNU`, which combines severable legal components.

## Source jurisdictions and precedence

A target jurisdiction can receive definitions from multiple registered
sources. The strength of a rule comes from its source, regardless of where
its conclusion is grounded. Effective precedence is the lexicographic
pair

```text
(jurisdictionPriority of source, rulePriority)
```

Both coordinates prefer larger values. A source ranked 20 has precedence
over one ranked 10 even when their local priorities are 1 and 100
respectively. Within a source, the higher local priority wins.

A `RuleId` contains the source ID and local priority. Valid contexts have
unique jurisdiction priorities across the registry and unique local
priorities inside each jurisdiction. Effective precedence is therefore
strict between distinct rules. Components severed from **one** joint
conclusion share that rule's ID and rank. Their shared rank matters for
[component defeat](#joint-exclusions-and-component-defeat).

## Direct defeat and revival

A rule with a true condition is effective for a component when it survives
defeat at that component. A directly opposing rule can defeat it if the
opposing rule is higher-ranked and is itself effective for the relevant
position. A false condition supplies no effective opposition. A triggered
rule that is itself defeated supplies no effective opposition either.

For example, take three rules in a single source, all with true conditions
and the same parties and target.

```text
10   Duty(A)
20   Duty(Negate A)
30   Privilege(A)
```

The privilege at 30 defeats the duty to refrain at 20. The defeated duty
to refrain can no longer defeat the duty at 10, so the duty to do A revives.
The snapshot assigns `T` to the duty to do A, `D` to the duty to refrain,
and `T` to the privilege. This is why a computation must know which
higher-ranked candidates survive, as well as which ones trigger.

Defeat attaches to the component for which the conflict occurs. For
example, a direct exception to the duty to do B can defeat B inside
`Duty (Joint A B)` while leaving A effective when its own scope is clear.
An exclusion directed at an entire joint combination can act on multiple
components, as described below.

## Joint exclusions and component defeat

### What an exclusion opposes

An exact position can oppose an affirmative joint position without
establishing a separate negative position for each member. There are three
ways the frontend encounters this.

| Exclusion | Joint position it opposes |
| --- | --- |
| `Privilege(Negate (Joint A B))` | Duty to do A and B together |
| `Duty(Elective (Negate A) (Negate B))` | Duty to do A and B together |
| `Immunity(Joint A B, H, C, J)` | Power of C over H to do A and B together in J |

For the duty cases, parties and target must match as described above.
For immunity, the holder and counterparty reverse when matching the
opposed power. The conflict consists of the exact exclusion plus all
components of the affirmative joint position. For A and B, effective
support for the whole conflict would require the exclusion and both
affirmative components simultaneously. An exclusion over a joint
competence therefore supplies no definition for a query about immunity
from either one of the component actions on its own.

### How precedence resolves the conflict

**Defeating the exclusion.** If every excluded affirmative component has
effective support strictly above the exclusion, those components defeat
the exclusion. A single higher joint rule can supply them, or separate
higher rules can supply them. Every qualifying component needs effective
support.

**Defeating a component.** A higher effective exclusion can defeat a lower
affirmative component when effective affirmative rules strictly above
that component supply every other excluded component. The companion rules
need to outrank the component being considered. They can be on either side
of the exclusion in the precedence order. With a missing, dormant,
defeated, or lower-ranked companion, the exclusion cannot defeat that
component by this mechanism alone.

For example, with all conditions true and the same source and parties,

```text
10   Duty(A)
15   Privilege(Negate (Joint A B))
20   Duty(B)
```

the privilege at 15 and B at 20 defeat A at 10. The snapshot contains
`Duty(A) = D`, `Duty(B) = T`, and the exact privilege at `T`.
Putting the exclusion at 5 makes it `D` because A and B both outrank it.
Making B's rule dormant leaves A at `T`, B at `N`, and the exclusion
at `T`, since there is no effective B with which A would complete the
prohibited combination. An external query for the joint Duty itself
returns `NonAtomicQuery` in each valid snapshot.

The same mechanism applies to an affirmative duty over the dual. A rule
`Duty(Elective (Negate A) (Negate B))` at 20 can defeat lower `Duty(B)`
at 8 when `Duty(A)` at 9 is effective. Here A survives, B is defeated,
and the duty over the elective remains a single active position.

### Components sharing a rule's rank

Suppose a rule at 10 itself declares `Duty (Joint A B)` and an effective
exclusion at 15 bars doing A and B together. A and B share the rule's
precedence. The joint rule would complete the excluded combination with
its tied components, so both components from that rule are defeated.
A separate supporting rule can still establish A or B. For example, adding
a lower rule for A alone can give A independent support once the joint
rule's B is defeated. The exclusion still prevents that collection of
rules from enforcing the prohibited joint combination.

The evaluator computes defeat against sets of incompatible components.
For the current rule it first accounts for effective support from
higher-ranked rules. If the outstanding part of a conflict is a single
component supplied by the current rule, that component is defeated. It
then applies tied defeats when the current rule could still fill every
outstanding member of a conflict together. A conflict that already lost
a required member through a singleton defeat does not also take down
the rest of that tie. Components outside the relevant exclusion remain
eligible for independent evaluation.

## How queries are evaluated

1. The evaluator validates the context and prepares the dependency order.
   A targeted query then verifies the target jurisdiction, party identifiers,
   action groundings, and canonical component count.
2. It evaluates each rule when the rule's potential prerequisites and
   defeaters have been evaluated. Conditions read observations, deeds
   emitted earlier in the same pass, and resolved prerequisite relations.
3. A triggered `Act` adds its deed to the tick's internal action set.
   A `Rel` contributes a status for each of its canonical components.
   The evaluator also records which specific rule remains effective at
   which component, since that evidence is needed for later defeat tests.
4. Contributions to each component are combined into the legal-state map.
   `queryAll` returns that map. A successful targeted query reads its
   one canonical component and uses `U` when there is no entry.

For a joint `RequireRelation`, the evaluator uses the internal TDNU fold
described above. A rule can therefore depend on a duty whose action is
`Joint A B`, which requires both component duties to be active. The public
targeted query accepts one canonical component, and `queryAll` provides
the full breakdown.

## Validation invariants

Validation is a prerequisite to either query, including when the requested
relation looks unrelated to the invalid rule. The checker returns its first
diagnostic in category order from A through E. Checks within a category
follow their order in the implementation. Direct observation insertion
checks only the supplied deed. It is possible to record some observations
before the entire forum is ready to query.

### Category A scope and referential integrity

**`UnknownJurisdiction JurisdictionId`.** Registry keys must agree with the
`jurisdictionId` on their records. Every target jurisdiction in a relational
conclusion or `RequireRelation` must exist in the registry. Every
institutional action grounding referenced by a rule, a nested action
condition, a relation action, or an observation must also exist there.
An action's grounding of `world` uses the physical domain, so that
grounding bypasses the registry lookup. A relation's target field still
requires a registered jurisdiction. The same scope check applies to a
targeted query following whole-context validation. An arbitrary actor name
can identify a free agent, so the actor field alone does not require a
registry entry.

**`NonConcreteRelationParty JuralRelation`.** The reserved identifier
`Anyone` cannot stand for the holder or counterparty of a conclusion,
prerequisite, or query target. The corresponding action can still use
`Anyone` to describe who may perform the conduct.

**`MissingObservations [Action]`.** Every atom in every `RequireAction`
needs a fact source. Named actors use the exact atom; `anyone` requires
a feed for the same deed name and grounding, followed by concrete actor
matching during evaluation. The diagnostic lists the missing atoms in
deterministic order, with duplicates removed. Both an explicit false
entry and a potential internal producer count toward coverage. Mentioning
an action only in a legal position requires no external sample.

**`RequiringUndefinedRelation RuleId JuralRelation`.** A
`RequireRelation q` needs at least one potential defining rule for each
canonical component of q. Matching includes the type, action, ordered
parties, and target. An opposing relation, a rule for another holder,
or evidence for just part of a joint prerequisite is insufficient.
Dormant and defeatable rules still count as potential definitions. This
prevents a prerequisite from referring to a component that is structurally
`U`. An ad hoc query over an undefined position remains legal and returns
`Right U` as long as the target itself is well formed.

### Category B observation boundary

**`NonAtomicObservation Action`.** An observation key must be a literal
`Atom`. Compound observations are rejected before their possible Boolean
value is considered. For example, `Negate A` is evaluated from A's fact,
so a caller observes A true or false.

**`NonConcreteObservation Action`.** Even a literal atom must have a
concrete factual actor. `Atom name anyone grounding` is a pattern and
cannot be recorded as an observation. An atom attributed to `world` can
record a natural event.

**`ContentiousObservation RuleId Action`.** An external observation cannot
give a value to an exact atom with an institutional producer in the same
forum. The diagnostic identifies a producing rule and the contested action.
The check is independent of the observation value and the producer's
current condition. Distinct actors or groundings give distinct atoms, so
an external observation for one can coexist with internal production of
another. The wildcard fact matcher can read several concrete facts from
both sources.

### Category C preemption and graph structure

**`DuplicateJurisdictionPriority Priority`.** Every registered
jurisdiction occupies a distinct position in the forum hierarchy, even
when it contributes no rules or conflicts with no other jurisdiction.
Inserting a value at an existing registry key replaces that entry in the
map, which is different from two registered IDs sharing a rank.

**`DuplicateRulePriority JurisdictionId Priority`.** Distinct rules inside
a source require distinct local priorities. Rules in different sources can
reuse a local number, since their source jurisdictions have different
ranks. Together these two priority invariants give deterministic
lexicographic preemption.

**`CyclicDependencies [RuleId]`.** The extended graph of factual
prerequisites, legal prerequisites, and potential defeat must be acyclic.
Validation checks self-dependencies and longer cycles. The diagnostic
contains the sorted IDs that belong to cyclic components. A downstream
rule waiting for a cycle appears in the list only if it also participates
in a cycle.

### Category D normative and action integrity

**`InconsistentDuties RuleId`.** A single duty conclusion cannot itself
supply an action and its jural dual. The check uses the normalized
components, so it also detects a single rule concluding
`Duty (Joint (Joint A B) (Elective (Negate A) (Negate B)))`. In that example
the rule would supply both A and B, plus a duty over their joint dual.
An inactive condition does not excuse an internally contradictory
conclusion. Conflicts between different rules proceed to precedence and
component defeat, including when both conditions are true.

**`NonAtomicInstitutionalAction RuleId Action`.** An `Act` conclusion
must be a literal atom. Even equivalent compound spellings such as
`Joint A A` are invalid emissions. Institutional deeds enter the factual
state as discrete actions. Compound factual conditions can then read
those atoms.

### Category E institutional authority

**`UnauthorizedInstitutionalAction RuleId Action`.** The following tests
apply to an atomic `Act`.

1. Its actor must identify a concrete agent. `Anyone` and `World` are
   forbidden institutional actors.
2. Its grounding must be institutional. Grounding in `World` would
   purport to create a physical fact directly.
3. If its actor names a registered jurisdiction, that jurisdiction's
   priority must be at most the source's priority. The source may act through
   itself or a subordinate, or attribute the deed to an identified free
   agent.
4. Its registered grounding must be the source or a subordinate. A source
   cannot alter the internal institutional state of a superior
   jurisdiction.

These tests use jurisdiction priority, not a rule's local priority.
They regulate autonomous `Act` conclusions. A `Rel` conclusion can
declare a legal position in a different registered target and compete
there using its source's precedence.

### Targeted query shape

**`NonAtomicQuery JuralRelation`.** After the context and the target's
scope validate, the targeted query requires exactly one canonical component.
A genuine joint Duty or Power has several components and raises this
diagnostic. An elective Duty, a joint Privilege or Immunity, or a duplicate
joint action that normalizes to one component is a valid query target.
The error carries the relation the caller supplied.

## Dependency graph and evaluation order

### Edges

Each vertex is a `RuleId` in the registered forum. The graph contains
potential dependencies discovered from the rules' syntax and precedence.
In the descriptions below, an arrow goes from a prerequisite rule to the
rule that needs it.

| Edge source | When a rule depends on it |
| --- | --- |
| Institutional action producer | A `RequireAction` input matches a concrete deed the producer can emit. The evaluator includes every matching producer, including any matched by a wildcard actor. |
| Relation producer | A `RequireRelation` can read a component that the producer defines. Matching includes relation type, canonical action, ordered parties, and target jurisdiction. Joint prerequisites include producers for each component. |
| Potential defeater or companion | A higher-ranked rule can supply an opposing position or another position needed to complete the same conflict. An exact joint exclusion can depend on higher supporters of all the excluded components. |

An external fact has no rule vertex. Repeated references to the same
producer are deduplicated. The graph includes every branch of every
condition and uses potential producers even when their conditions happen
to be false in the given snapshot.

Defeat dependencies use the same incompatible sets as runtime defeat.
For each current rule, the planner retains a candidate conflict only if
some higher producer could fill each position outside that rule's own
declared components. The graph then includes those higher producers
whose effectiveness might decide the conflict. This also includes
potential companion rules needed to decide whether a higher exclusion
defeats a particular component. Any observed truth or dormancy relevant to
the conflict is applied at evaluation time.

### Sorting and cycle diagnostics

Kahn's algorithm starts with the rules that have no prerequisites. It
takes the next ready rule in `RuleId` order, removes that rule from its
dependents' incoming edges, and releases each dependent once its
prerequisites are exhausted. Among independent rules the order is
deterministic. Effective precedence enters through the defeat dependencies
and the candidate-support test. A higher rule can read a fact emitted by
a lower rule as long as the extended graph permits it.

If work remains and no rule is ready, the evaluator extracts the actual
cyclic strongly connected components of the remaining graph. For example,

```text
Rule 1   RequireRelation(Duty A)  =>  Act(notice)
Rule 2   RequireAction(notice)   =>  Rel(Duty A)
Rule 3   RequireRelation(Duty A)  =>  Rel(Power B)

Edges   1 → 2, 2 → 1, 2 → 3
Cycle   1 and 2
```

Rule 3 depends on the cycle and does not take part in it. The diagnostic
lists rules 1 and 2 with their source IDs. Defeat can create a cycle even
without an `Act`: suppose a lower rule defines `Duty A`, and a higher
rule concludes `Duty (Negate A)` on condition that `Duty A` is active.
The lower rule must wait for its higher potential defeater, which in turn
must wait for the lower rule's result. The forum is therefore rejected
before snapshot evaluation.

## Indexes and operational limits

The planner indexes action producers by exact atom and relation producers
by canonical component. For wildcard fact inputs it groups available facts
by deed name and grounding. This limits the actor test to that group. An
incompatibility index maps each canonical relation component to the
conflict sets it can participate in. Planning then tests the relevant
higher-ranked producers of the positions in those sets.

During evaluation the engine records the best TDNU value per canonical
component, the set of deeds emitted so far, and the set of effective
`(RuleId, JuralRelation)` pairs. Relation statuses answer condition
lookups. The rule-specific set preserves the precedence evidence used
by component defeat. For example, a component that is `T` only because
of a weaker rule cannot act as the higher-ranked companion of a
stronger one.

Each public query validates and evaluates its supplied context.
`queryAll` is the entry point for retrieving every defined component in a
single evaluation. The result is a finite map and clients can use ordinary
map operations when they already have canonical keys. Work depends on the
size of the rules, the normalized actions, the relevant wildcard buckets,
and the number of candidate supporters and dependency edges. A densely
connected conflict set or a large shared deed bucket can involve many
candidates. The notation here describes Haskell values constructed with
the public constructors.

## Running the frontend

From the repository root with GHC installed, run

```sh
runghc -ifrontend/src frontend/test/Main.hs
```

With Cabal, run `cabal test frontend-tests` from `frontend`. The frontend
regression suite covers the observation boundary, wildcard matching,
normalization, exact privileges and immunities, defeat and revival,
joint-rule ties, the query boundary, institutional authority, and both
prerequisite and defeat cycles. [Frontend regressions](test/Main.hs)

The frontend modules define the public data, invariant checker, and evaluator.
[Syntax](src/HMC/Syntax.hs) · [Invariants](src/HMC/Invariants.hs) ·
[Query](src/HMC/Query.hs)

The Lean directory translates the current TDNU frontend and documents its
proofs and cross-language verification scope. The conformance runner
compares the two current implementations. [Lean model](../proof/README.md)
