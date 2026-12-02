# The H-KM3 Calculus Relational Type System (Formal Specification)

---

## 1. The Core Ground Types and Ground Signature Registry

Every entity in the H-KM3 universe belongs to one of eight foundational, mutually disjoint sorts. The system is formalized within a constructive, multi-sorted type theory equipped with classical meta-theoretic reasoning for syntactic identity and decidable relations.

### 1.1. Foundational Sorts

* **Agent**: The open, uninterpreted foundational sort of discrete legal persons:
  `Agent` (equipped with decidable identity `(=) : Agent × Agent → Bool`).
  * *Ontological & Type-Theoretic Rationale*: `Agent` is deliberately uninterpreted rather than defined as a closed enumeration. In legal ontology, personhood is an open-world category admitting natural persons, corporate entities, sovereign states, and autonomous institutions. Decidability of identity guarantees that counterparty attribution in directed legal relations is always computable without committing to an arbitrary, hardcoded list of entities.
* **OptionAgent**: The nullable agential attribution sort:
  `OptionAgent ::= None | Some(agent : Agent)`.
  * *Jurisprudential & Ontological Rationale*: Conduct in a legal calculus is not restricted to deliberate human action. Many legally operative occurrences are impersonal events, forces of nature, natural contingencies, passage of time, market fluctuations, or *force majeure* ("Acts of God").
  * When `actor = None`: The conduct term denotes an impersonal natural event, objective occurrence, or external boundary trigger that "just happens" without deliberate agential causality.
  * When `actor = Some(A)`: The conduct term denotes personal agential conduct attributed specifically to legal person `A`.
  * This nullable attribution allows the same action algebra `Σ` to govern both physical human performances and impersonal boundary conditions triggering legal consequences, preventing the need for two disjoint action algebras.
* **M3**: McCarthy's 3-valued definedness truth lattice `{T, F, U}`:
  * `T` = Verified / Compliant / Active
  * `F` = Breached / Falsified / Extinguished / Revoked
  * `U` = Dormant / Undefined / Inapplicable Condition Precedent / Excused (Suppressed)
  * *Lattice Order*: Directed information order `U ⊑ T` and `U ⊑ F`, with `T` and `F` flat and mutually inconsistent.
  * *Jurisprudential Rationale*: Classical 2-valued Boolean logic suffers from the *Deontic Fallacy of False Breach*: if an operative condition precedent is pending or inapplicable, a two-valued system must evaluate the condition as false, erroneously collapsing an unactivated, dormant right into an actionable breach. `M3` isolates genuine breach (`F`) from mere contractual dormancy or non-activation (`U`).
* **Modality**: The fundamental Hohfeldian relational sort:
  `Modality ::= Duty | Power`.
  * *Jurisprudential Rationale*: Enforces the strict demarcation between First-Order Conduct Relations (duties governing physical action and forbearance) and Second-Order Competence Relations (powers authorizing the alteration of legal status and institutional relationships), following Wesley Newcomb Hohfeld and H.L.A. Hart.
* **Priority**: The discrete extended integer priority rank sort:
  `Priority ::= negInf | fin(val : ℤ) | posInf` (representing `ℤ ∪ {+∞, -∞}`).
  * *Order Structure*: Linearly ordered chain: `negInf < fin(z₁) < fin(z₂) < posInf` whenever `z₁ < z₂` in `ℤ`.
  * *Jurisprudential Rationale*: Legal hierarchies require both discrete, incremental ranking (*Lex Specialis*) and absolute constitutional boundaries (*Lex Superior*). Extended discrete integers allow constitutional guarantees to be anchored at `posInf` (un-preemptible) and base default assumptions at `negInf` (universally subordinate).
* **Action**: Primitive and composite conduct terms belonging to the inductive term algebra `Σ / ≡_Σ`, quotiented by the equational theory of concurrent and alternative conduct.
  * *Algebraic Rationale*: Physical acts and institutional legal transactions are terms in an algebraic structure rather than propositions. This shields the calculus from classic deontic paradoxes that occur when actions are conflated with logical propositions.
* **Element**: The inductive prerequisite sort querying boundary signals, powers, or duties.
  * *Stratification Rationale*: Prerequisites are partitioned into three explicit constructors to cleanly separate external empirical observations from internal, recursive legal evaluations, preventing circular dynamic loops.
* **Rule**: A Cartesian record pairing a unique identifier, an intra-jurisdiction priority, a finite set of prerequisite elements, a jural modality, an action term, a directed agential pair (`obligor`, `obligee`), and a normative consequence.
* **Jurisdiction**: An autonomous, immutable formal normative order pairing a unique system identifier, a base jurisdiction priority rank, and an active rule set.
* **Bool**: The standard meta-theoretic binary sort `{true, false}` governing syntactic identity, decidable relations, and rule conflict detection (`Conflicts`).

---

### 1.2. The Ground Function Signature Registry

#### Priority Ordering & Rule Preemption
* `RulesOf : Jurisdiction → Set Rule`
  * *Role*: Projects the finite active set of rules comprising a legal order.
* `JurisdictionPriorityOf : Jurisdiction → Priority`
  * *Role*: Extracts the constitutional hierarchical tier of a jurisdiction.
* `HasPrecedenceOver : Rule × Rule × Jurisdiction × Jurisdiction → Bool`
  * *Role*: Evaluates the strict, asymmetric preemption order between two rules across or within jurisdictions, operationalizing *Lex Superior* (jurisdictional tier dominance) and *Lex Specialis* (local priority rank dominance).

#### Action Algebra, Duality & Equational Equivalence
* `atomPos : String × OptionAgent → Action`
  * *Role*: Injects an affirmative atomic action with nullable agential attribution.
* `atomNeg : String × OptionAgent → Action`
  * *Role*: Injects a primary forbearance / negative atomic action with nullable agential attribution.
* `joint : Action × Action → Action` *(α ⊗ β)*
  * *Role*: Constructs concurrent, cumulative conduct requiring simultaneous execution.
* `elective : Action × Action → Action` *(α ⊕ β)*
  * *Role*: Constructs alternative, elective conduct satisfiable by performing either constituent act.
* `negate : Action → Action` *(~α)*
  * *Role*: The involutive jural dual operator mapping an action to its contradictory opposite.
* `≡_Σ : Action × Action → Bool`
  * *Role*: The decidable semantic action equivalence predicate deciding congruence modulo the Associative, Commutative, and Idempotent (ACI) equational theory.

#### Element Constructors & Satisfaction Evaluators
* `RequireAction : Action × M3 × M3 → Element`
  * *Role*: Declares an empirical boundary condition comparing an external input signal against an expected truth value benchmark.
* `RequireDuty : Action × Agent × Agent × M3 → Element`
  * *Role*: Declares an institutional condition requiring an internal first-order duty to resolve to an expected truth value.
* `RequirePower : Action × Agent × Agent × M3 → Element`
  * *Role*: Declares an institutional condition requiring an internal second-order competence power to resolve to an expected truth value.
* `CheckElement : Element × Jurisdiction → M3`
  * *Role*: Denotational evaluation function determining the 3-valued satisfaction of an individual prerequisite.
* `ElementsSatisfied : Rule × Jurisdiction → M3`
  * *Role*: Aggregate prerequisite satisfaction operator mapping a rule's checklist to `M3`.

#### M3 Logic Functions, Defeat & Connectives
* `cond : M3 × M3 × M3 → M3`
  * *Role*: The fundamental 3-valued sequential conditional operator (*McCarthy Conditional*). Evaluates `cond(c, t, f)`: if condition `c = T`, yields consequence `t`; if `c = F`, yields fallback `f`; if `c = U`, preserves dormancy/undefinedness `U`. This provides lawyers with direct conditional logic for conditions precedent and fallback penalties without paradoxes of material implication.
* `not_M3 : M3 → M3`
  * *Role*: Universal involutive monotonic negation over the 3-valued lattice.
* `and_K : M3 × M3 → M3`
  * *Role*: Symmetric Strong Kleene conjunction (indeterminate `U` suppressed if one conjunct is `F`).
* `or_K : M3 × M3 → M3`
  * *Role*: Symmetric Strong Kleene disjunction (indeterminate `U` suppressed if one disjunct is `T`).
* `and_K_all : Set M3 → M3` *(⋀^K)*
  * *Role*: Quantified Strong Kleene conjunction over finite subsets of truth values.
* `or_K_all : Set M3 → M3` *(⋁^K)*
  * *Role*: Quantified Strong Kleene disjunction over finite subsets of truth values.
* `Conflicts : Rule × Rule → Bool`
  * *Role*: Decidable pairwise rule incompatibility predicate identifying normative antinomies.
* `IsDefeated : Rule × Jurisdiction → M3`
  * *Role*: Non-monotonic circumscriptive defeater predicate identifying preemption by superior active rules. Recursively evaluates whether higher-priority defeaters are themselves undefeated, enforcing the Principle of Revival without circular deadlock.s
* `EffectiveCondition : Rule × Jurisdiction → M3`
  * *Role*: Defeasible dynamic antecedent operator combining condition satisfaction and non-defeat.

#### First-Order Jural Relations (Conduct)
* `Duty : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Dynamic detachment of affirmative or negative obligations.
* `Claim : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Hohfeldian correlative of duty; entitlement held by obligee.
* `Privilege : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Hohfeldian opposite of duty; liberty to act without breach.
* `NoRight : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Hohfeldian correlative of privilege; counterparty's absence of legal claim.

#### Second-Order Jural Relations (Competence)
* `Power : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Dynamic detachment of secondary institutional competence.
* `Liability : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Hohfeldian correlative of power; risk of having legal status altered.
* `Immunity : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Hohfeldian opposite of power; shield against institutional alteration.
* `Disability : Action × Agent × Agent × Jurisdiction → M3`
  * *Role*: Hohfeldian correlative of immunity; lack of legal competence.

#### Static Validation & Meta-Predicates
* `Jurisdiction_WF : Jurisdiction → Prop`
  * *Role*: Theoretical structural well-formedness predicate ensuring injectivity, decidability, and acyclicity.
* `ConsistentJurisdiction : Jurisdiction → Prop`
  * *Role*: Axiom D deontic and competence consistency asserting impossibility of active contradictions.

---

## 2. Structural Definitions of `Element`, `Rule`, and `Jurisdiction`

Boundary signals enter the system as empirical action evaluations in `M3`. Prerequisites are stratified into distinct inductive constructors to eliminate circular dynamic loops.

### 2.1. The Legal Element Inductive Sort (`Element`)

An element is defined inductively by three formal constructors:

```text
Element ::= RequireAction(action : Action, signal : M3, expected : M3)
          | RequireDuty(action : Action, obligor : Agent, obligee : Agent, expected : M3)
          | RequirePower(action : Action, obligor : Agent, obligee : Agent, expected : M3)
```

#### Denotational Semantics of Individual Elements (`CheckElement`):
Evaluation utilizes the McCarthy conditional `cond` to preserve undefinedness (`U`) when an empirical signal or recursive sub-query is unverified, resolving to `M3.T` on exact match and `M3.F` on definite mismatch:

```text
CheckElement(RequireAction(act, signal, expected), jur) ≡
  cond(signal == expected, M3.T, cond(signal == M3.U, M3.U, M3.F))

CheckElement(RequireDuty(act, obl, oblg, expected), jur) ≡
  let actual = Duty(act, obl, oblg, jur)
  cond(actual == expected, M3.T, cond(actual == M3.U, M3.U, M3.F))

CheckElement(RequirePower(act, obl, oblg, expected), jur) ≡
  let actual = Power(act, obl, oblg, jur)
  cond(actual == expected, M3.T, cond(actual == M3.U, M3.U, M3.F))
```

#### Prerequisite Checklist Satisfaction (`ElementsSatisfied`):
A rule's prerequisite checklist evaluates via quantified Strong Kleene conjunction over its finite set of elements:

```text
ElementsSatisfied(r : Rule, jur : Jurisdiction) : M3 ≡
  ⋀^K { CheckElement(e, jur) | e ∈ r.elements }
```
*(An unconditional rule with `r.elements = ∅` yields `⋀^K ∅ = M3.T`).*

---

### 2.2. The `Rule` Record Sort
Every rule commands a directed Hohfeldian relation between an `obligor` and an `obligee` concerning an `action`. Whether the rule attaches a First-Order Conduct obligation or a Second-Order Competence power is parameterized by `modality`:

```text
Rule ≡ ⟨ id : String,
         priority : Priority,
         elements : Set Element,
         modality : Modality,
         action : Action,
         obligor : Agent,
         obligee : Agent,
         consequence : M3 ⟩
```

* Under `modality = Modality.Duty`: `obligor` is bound to perform or forbear `action` for the benefit of `obligee`.
* Under `modality = Modality.Power`: `obligor` is legally empowered to alter the legal standing of `obligee` via institutional `action`.

---

### 2.3. The `Jurisdiction` Record Sort
A `Jurisdiction` represents an autonomous, immutable, ranked normative order:

```text
Jurisdiction ≡ ⟨ id : String,
                 priority : Priority,
                 rules : Set Rule ⟩
```

---

## 3. Unified Specification of System Invariants

All validity guarantees in H-KM3 are consolidated under explicit, statically checkable invariants. A legal order is structurally well-formed (`Jurisdiction_WF(jur)`) and normatively sound (`ConsistentJurisdiction(jur)`) if and only if it satisfies the following unified criteria:

```text
IntraJurisdictionRuleInjectivity(jur : Jurisdiction) : Prop ≡
  ∀ r₁ r₂ ∈ jur.rules, r₁ ≠ r₂ ⟹ r₁.priority ≠ r₂.priority

ConflictScopedGlobalInjectivity(jur : Jurisdiction) : Prop ≡
  ∀ r₁ r₂ ∈ jur.rules, (r₁ ≠ r₂ ∧ Conflicts(r₁, r₂) = true) ⟹
    (HasPrecedenceOver(r₁, r₂, jur, jur) = true ⊻ HasPrecedenceOver(r₂, r₁, jur, jur) = true)

AcyclicNormativeDependencies(jur : Jurisdiction) : Prop ≡
  ∀ r ∈ jur.rules, ¬ TransitiveClosure(RuleDependsOn(jur))(r, r)

Jurisdiction_WF(jur : Jurisdiction) : Prop ≡
  IntraJurisdictionRuleInjectivity(jur) ∧
  ConflictScopedGlobalInjectivity(jur) ∧
  AcyclicNormativeDependencies(jur)

ConsistentJurisdiction(jur : Jurisdiction) : Prop ≡
  Jurisdiction_WF(jur) ∧
  (∀ α A B, ¬ (Duty(α, A, B, jur) = M3.T ∧ Duty(negate(α), A, B, jur) = M3.T)) ∧
  (∀ α A B, ¬ (Power(α, A, B, jur) = M3.T ∧ Power(α, A, B, jur) = M3.F))
```

### Invariant 1: Local Priority Injectivity (`IntraJurisdictionRuleInjectivity`)
* **Formal Definition**: `∀ r₁ r₂ ∈ jur.rules, r₁ ≠ r₂ ⟹ r₁.priority ≠ r₂.priority`
* **Jurisprudential Rationale**: Prevents arbitrary, non-deterministic execution within a single contract or legal code (*Lex Specialis* injectivity). No two distinct rules in the same jurisdiction may occupy the same discrete priority rank.

### Invariant 2: Conflict-Scoped Global Injectivity / Preemption Decidability (`ConflictScopedGlobalInjectivity`)
* **Formal Definition**: `∀ r₁ r₂ ∈ jur.rules, (r₁ ≠ r₂ ∧ Conflicts(r₁, r₂) = true) ⟹ (HasPrecedenceOver(r₁, r₂, jur, jur) = true ⊻ HasPrecedenceOver(r₂, r₁, jur, jur) = true)`
* **Jurisprudential Rationale**: Eliminates normative antinomies. Whenever two rules genuinely conflict (commanding incompatible consequences or dual actions for the same parties and modality), their preemption order must strictly resolve the conflict. This guarantees that one rule unambiguously preempts the other via *Lex Superior* or *Lex Specialis*.

### Invariant 3: Acyclic Extended Normative Dependencies (`AcyclicNormativeDependencies`)
* **Formal Definition**: `∀ r ∈ jur.rules, ¬ TransitiveClosure(RuleDependsOn(jur))(r, r)`
* **Extended Dependency Graph (G\*)**: The graph G\* = (V, E) has vertices V = `jur.rules` and directed edges `RuleDependsOn(jur)(r₁, r₂)` formed by two distinct legal dependency mechanisms:
  1. **Prerequisite Edges**: Rule `r₁` queries a duty or power whose normalized action matches rule `r₂` (`Element.RequireDuty` or `Element.RequirePower`).
  2. **Defeat Edges**: Rule `r₁` conflicts with rule `r₂` (`Conflicts(r₁, r₂) = true`) and `r₂` has higher precedence (`HasPrecedenceOver(r₂, r₁, jur, jur) = true`). Evaluating whether `r₁` is defeated requires first evaluating whether `r₂` is satisfied.
* **Jurisprudential Rationale**: Guarantees total operational termination without cyclic deadlocks. Cross-contract circular conditions (e.g., Contract A activating if Contract B breaches, while Contract B activates if Contract A breaches) and defeat-prerequisite loops are rejected at compile time.

### Invariant 4: Axiom D Normative Consistency (`ConsistentJurisdiction`)
* **Formal Definition**: `Jurisdiction_WF(jur)` holds, and simultaneously:
  1. `∀ α A B, ¬ (Duty(α, A, B, jur) = M3.T ∧ Duty(negate(α), A, B, jur) = M3.T)` (no simultaneous active duty to perform and refrain).
  2. `∀ α A B, ¬ (Power(α, A, B, jur) = M3.T ∧ Power(α, A, B, jur) = M3.F)` (no simultaneous active power and revoked power).
* **Jurisprudential Rationale**: Enforces classical Kantian consistency (*ought implies can*) and institutional coherence. A system cannot assert both performance and forbearance as binding obligations, nor can it validate an institutional state mutation as both empowered and nullified.

---

## 4. Action Term Algebra (Σ), Duality & Canonical Equivalence

Conduct terms belong to the free algebra `Action` quotiented by the equational congruence `≡_Σ`:

```text
OptionAgent ::= None | Some(agent : Agent)

Action ::= atomPos(name : String, actor : OptionAgent)
         | atomNeg(name : String, actor : OptionAgent)
         | joint(action1 : Action, action2 : Action)
         | elective(action1 : Action, action2 : Action)
```

### 4.1. Jural Dual Operator (Involution: `negate`)

The jural dual operator `negate : Action → Action` expresses contradictory conduct (performance versus refraining):

```text
negate(atomPos(name, actor)) ≡ atomNeg(name, actor)
negate(atomNeg(name, actor)) ≡ atomPos(name, actor)
negate(joint(α, β))          ≡ elective(negate(α), negate(β))
negate(elective(α, β))       ≡ joint(negate(α), negate(β))
```

### 4.2. Action Equational Theory (ACI)
The action algebra is governed by Associativity, Commutativity, Idempotence, and De Morgan Duality:
1. **Involution**: `negate(negate(α)) = α`
2. **Commutativity**: `joint(α, β) ≡_Σ joint(β, α)` and `elective(α, β) ≡_Σ elective(β, α)`
3. **Associativity**: `joint(joint(α, β), γ) ≡_Σ joint(α, joint(β, γ))` and `elective(elective(α, β), γ) ≡_Σ elective(α, elective(β, γ))`
4. **Idempotence**: `joint(α, α) ≡_Σ α` and `elective(α, α) ≡_Σ α`
5. **De Morgan Homomorphisms**:
   * `negate(joint(α, β)) ≡_Σ elective(negate(α), negate(β))`
   * `negate(elective(α, β)) ≡_Σ joint(negate(α), negate(β))`

The decidable semantic action equivalence relation `≡_Σ : Action × Action → Bool` decides congruence under the ACI equational theory.

---

## 5. Dynamic Normative Detachment & Hohfeldian Relations

Normative detachment resolves the active legal state of a jurisdiction for a specific party, counterparty, action, and modality. Detachment operates via prioritized choice over the partially ordered set of non-defeated rules.

### 5.1. Applicable & Active Rule Detachment
For modality `m`, conduct `α`, obligor `A`, obligee `B`, and jurisdiction `jur`:

1. **Applicable Rule Set**:
```text
R(m, α, A, B, jur) ≡ { r ∈ jur.rules | r.modality == m ∧ r.obligor == A ∧ r.obligee == B ∧ (r.action ≡_Σ α) }
```
2. **Active Rule Set**:
```text
R_active(m, α, A, B, jur) ≡ { r ∈ R(m, α, A, B, jur) | ElementsSatisfied(r, jur) == M3.T ∧ IsDefeated(r, jur) == M3.F }
```
3. **Normative Detachment Operator**:
```text
DetachedConsequence(R_active, jur) ≡
  if R_active ≠ ∅ then
    (max_{HasPrecedenceOver} R_active).consequence
  else if ∃ r ∈ R(m, α, A, B, jur), ElementsSatisfied(r, jur) == M3.U ∧ IsDefeated(r, jur) ≠ M3.T then
    M3.U
  else
    M3.U
```

### 5.2. The Eight Hohfeldian Relations

The calculus formalizes Wesley Newcomb Hohfeld's relational taxonomy into two disjoint squares of oppositions and correlatives:

```text
       FIRST-ORDER (CONDUCT)                 SECOND-ORDER (COMPETENCE)

     Duty ◄─────────────► Claim              Power ◄─────────────► Liability
      ▲ ▲                   ▲ ▲               ▲ ▲                   ▲ ▲
      │ │   Jural           │ │               │ │   Jural           │ │
      │ │   Opposites       │ │               │ │   Opposites       │ │
      ▼ ▼                   ▼ ▼               ▼ ▼                   ▼ ▼
  Privilege ◄───────────► NoRight           Immunity ◄───────────► Disability
```

#### First-Order Conduct Relations:
* **Duty**: An affirmative or negative obligation binding an obligor towards an obligee:
```text
Duty(α, obligor, obligee, jur) ≡
  match α with
  | joint(X, Y) => and_K(Duty(X, obligor, obligee, jur), Duty(Y, obligor, obligee, jur))
  | _ => DetachedConsequence(R_active(Modality.Duty, α, obligor, obligee, jur), jur)
```
* **Claim**: The jural correlative of Duty. An entitlement held by an obligee against an obligor:
```text
Claim(α, obligee, obligor, jur) ≡ Duty(α, obligor, obligee, jur)
```
* **Privilege (Liberty)**: The jural opposite of Duty. The legal freedom to perform conduct without counterparty right to judicial enforcement:
```text
Privilege(α, obligor, obligee, jur) ≡ not_M3(Duty(negate(α), obligor, obligee, jur))
```
* **NoRight**: The jural correlative of Privilege and opposite of Claim:
```text
NoRight(α, obligee, obligor, jur) ≡ Privilege(α, obligor, obligee, jur)
```

#### Second-Order Competence Relations:
* **Power**: Legal competence authorizing an obligor to alter the legal entitlements of an obligee:
```text
Power(α, obligor, obligee, jur) ≡
  match α with
  | joint(X, Y) => and_K(Power(X, obligor, obligee, jur), Power(Y, obligor, obligee, jur))
  | _ => DetachedConsequence(R_active(Modality.Power, α, obligor, obligee, jur), jur)
```
* **Liability**: The jural correlative of Power. The legal vulnerability to having one's status altered:
```text
Liability(α, obligee, obligor, jur) ≡ Power(α, obligor, obligee, jur)
```
* **Immunity**: The jural opposite of Power. Legal exemption from having one's entitlements altered by a counterparty:
```text
Immunity(α, obligee, obligor, jur) ≡ not_M3(Power(α, obligor, obligee, jur))
```
* **Disability**: The jural correlative of Immunity. The total absence of legal competence:
```text
Disability(α, obligor, obligee, jur) ≡ Immunity(α, obligee, obligor, jur)
```

---

## 6. Axiom-Free Foundation & Jurisprudential Theorems

The H-KM3 Calculus contains **zero non-logical axioms**. All properties—including the non-self-duality of conduct—are constructively proven theorems grounded in the algebraic structure of `Action` and the definedness properties of `M3`.

### 6.1. The Fundamental Action Duality Metatheorem

#### `action_not_self_dual`
```text
Theorem action_not_self_dual: ∀ α ∈ Action, ¬ (α ≡_Σ negate(α))
```
* **Jurisprudential Rationale (Why)**: An action and its refraining prohibition are mutually exclusive in legal philosophy. If performing an act were semantically identical to refraining from it, the deontic distinction between compliance and violation would collapse into absurdity.
* **Proof Mechanics (How)**: The term algebra `Σ / ≡_Σ` admits a parity valuation homomorphism `ν : Action → Bool` defined by:
  `ν(atomPos(_, _)) = true`, `ν(atomNeg(_, _)) = false`, `ν(joint(a, b)) = ν(a) ∧ ν(b)`, and `ν(elective(a, b)) = ν(a) ∨ ν(b)`.
  By structural induction, `ν(negate(α)) = ¬ ν(α)`. Because `≡_Σ` preserves `ν`, the assumption `α ≡_Σ negate(α)` implies `ν(α) = ν(negate(α)) = ¬ ν(α)`, which is a contradiction in meta-theoretic Boolean logic. Thus, non-self-duality is a constructively proven theorem without requiring an axiomatic postulate.

---

### 6.2. Theorem Group 0: Core Algebraic, Action & Preemption Lemmas

#### `dual_involution`
```text
Theorem dual_involution: ∀ α ∈ Action, negate(negate(α)) = α
```
* **Jurisprudential Rationale (Why)**: Double negation elimination in conduct. Refraining from refraining is identical to affirmative performance.
* **Proof Mechanics (How)**: Proven by structural induction on the constructors of `Action`.

#### `not_M3_involutive`
```text
Theorem not_M3_involutive: ∀ x ∈ M3, not_M3(not_M3(x)) = x
```
* **Jurisprudential Rationale (Why)**: Negation of legal status in McCarthy's definedness lattice is strictly involutive (`T` maps to `F`, `F` to `T`, `U` to `U`).
* **Proof Mechanics (How)**: Proven by exhaustive case analysis over the finite domain `{T, F, U}`.

#### `action_dual_neq`
```text
Theorem action_dual_neq: ∀ α ∈ Action, α ≠ negate(α)
```
* **Jurisprudential Rationale (Why)**: An action term can never be syntactically identical to its dual.
* **Proof Mechanics (How)**: Proven by case analysis on constructor disjointness of `Action`.

#### `action_not_self_dual_bool`
```text
Theorem action_not_self_dual_bool: ∀ α ∈ Action, (α ≡_Σ negate(α)) = false
```
* **Jurisprudential Rationale (Why)**: Provides a computable boolean decision procedure witnessing action non-self-duality.
* **Proof Mechanics (How)**: Proven by reflecting the `action_not_self_dual` theorem into the boolean decision function.

#### `priority_asymmetry` & `precedence_asymmetry`
```text
Theorem priority_asymmetry:
  ∀ p₁ p₂ ∈ Priority, (Priority.gt(p₁, p₂) = true ∧ Priority.gt(p₂, p₁) = true) ↔ False

Theorem precedence_asymmetry:
  ∀ r₁ r₂ ∈ Rule, ∀ j₁ j₂ ∈ Jurisdiction,
  (HasPrecedenceOver(r₁, r₂, j₁, j₂) = true ∧ HasPrecedenceOver(r₂, r₁, j₂, j₁) = true) ↔ False
```
* **Jurisprudential Rationale (Why)**: Precedence is asymmetric across and within jurisdictions. Two legal rules cannot simultaneously preempt each other.
* **Proof Mechanics (How)**: Unfolded definitions of strict linear order on discrete priorities and the irreflexivity of lexicographical preemption.

#### `semanticActionEq` Equivalence Properties
```text
Theorem semanticActionEq_refl: ∀ α ∈ Action, (α ≡_Σ α) = true
Theorem semanticActionEq_symm: ∀ α β ∈ Action, (α ≡_Σ β) = true ⟹ (β ≡_Σ α) = true
Theorem semanticActionEq_trans: ∀ α β γ ∈ Action, (α ≡_Σ β) = true ∧ (β ≡_Σ γ) = true ⟹ (α ≡_Σ γ) = true
```
* **Jurisprudential Rationale (Why)**: Proves that semantic action equivalence modulo the equational theory is a decidable equivalence relation.
* **Proof Mechanics (How)**: Reflexivity, symmetry, and transitivity of the quotient congruence relation over canonical equational normal forms.

---

### 6.3. Theorem Group 1: Conjunction Product Homomorphisms

#### `theorem_duty_conjunction_product`
```text
Theorem theorem_duty_conjunction_product:
  ∀ X Y ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Duty(joint(X, Y), A, B, jur) = and_K(Duty(X, A, B, jur), Duty(Y, A, B, jur))
```
* **Jurisprudential Rationale (Why)**: An obligation to perform concurrent conduct `X ⊗ Y` holds if and only if both `X` and `Y` are individually obligatory.
* **Proof Mechanics (How)**: Definitional theorem proven by reflexivity directly from the structural inductive definition of `Duty`.

#### `theorem_power_conjunction_product`
```text
Theorem theorem_power_conjunction_product:
  ∀ X Y ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Power(joint(X, Y), A, B, jur) = and_K(Power(X, A, B, jur), Power(Y, A, B, jur))
```
* **Jurisprudential Rationale (Why)**: Legal competence to execute a joint institutional transformation `X ⊗ Y` requires concurrent competence over both constituent acts.
* **Proof Mechanics (How)**: Definitional theorem proven by reflexivity directly from the structural inductive definition of `Power`.

---

### 6.4. Theorem Group 2: Complete Hohfeldian Structural Identities

#### `hohfeld_claim_duty_correlative`
```text
Theorem hohfeld_claim_duty_correlative:
  ∀ α ∈ Action, ∀ B A ∈ Agent, ∀ jur ∈ Jurisdiction,
  Claim(α, B, A, jur) = Duty(α, A, B, jur)
```
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's first-order correlative: B holds a Claim against A if and only if A owes a Duty to B.
* **Proof Mechanics (How)**: Definitional equality.

#### `hohfeld_privilege_duty_opposite`
```text
Theorem hohfeld_privilege_duty_opposite:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Privilege(α, A, B, jur) = not_M3(Duty(negate(α), A, B, jur))
```
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's first-order opposite: A holds a Privilege to perform `α` towards B if and only if A lacks a Duty to refrain (`negate(α)`).
* **Proof Mechanics (How)**: Definitional equality.

#### `hohfeld_noright_privilege_correlative` & `hohfeld_noright_claim_opposite`
```text
Theorem hohfeld_noright_privilege_correlative:
  ∀ α ∈ Action, ∀ B A ∈ Agent, ∀ jur ∈ Jurisdiction,
  NoRight(α, B, A, jur) = Privilege(α, A, B, jur)

Theorem hohfeld_noright_claim_opposite:
  ∀ α ∈ Action, ∀ B A ∈ Agent, ∀ jur ∈ Jurisdiction,
  NoRight(α, B, A, jur) = not_M3(Claim(negate(α), B, A, jur))
```
* **Jurisprudential Rationale (Why)**: B having No-Right against A is the correlative of A's Privilege, and the opposite of B holding a Claim over A's refraining.
* **Proof Mechanics (How)**: Definitional equality.

#### `hohfeld_liability_power_correlative`
```text
Theorem hohfeld_liability_power_correlative:
  ∀ α ∈ Action, ∀ B A ∈ Agent, ∀ jur ∈ Jurisdiction,
  Liability(α, B, A, jur) = Power(α, A, B, jur)
```
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's second-order correlative: B is under a Liability to A's institutional act if and only if A holds the legal Power.
* **Proof Mechanics (How)**: Definitional equality.

#### `hohfeld_immunity_power_opposite` & `hohfeld_disability_immunity_correlative` & `hohfeld_disability_liability_opposite`
```text
Theorem hohfeld_immunity_power_opposite:
  ∀ α ∈ Action, ∀ B A ∈ Agent, ∀ jur ∈ Jurisdiction,
  Immunity(α, B, A, jur) = not_M3(Power(α, A, B, jur))

Theorem hohfeld_disability_immunity_correlative:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Disability(α, A, B, jur) = Immunity(α, B, A, jur)

Theorem hohfeld_disability_liability_opposite:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Disability(α, A, B, jur) = not_M3(Liability(α, B, A, jur))
```
* **Jurisprudential Rationale (Why)**: Completes the second-order Hohfeldian square: Immunity is the absence of counterparty Power; Disability is the correlative of Immunity and the opposite of Liability.
* **Proof Mechanics (How)**: Definitional equality.

#### `duty_from_privilege` & `power_from_immunity`
```text
Theorem duty_from_privilege:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Duty(α, A, B, jur) = not_M3(Privilege(negate(α), A, B, jur))

Theorem power_from_immunity:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Power(α, A, B, jur) = not_M3(Immunity(α, B, A, jur))
```
* **Jurisprudential Rationale (Why)**: Demonstrates exact reversible duality: Duties and Powers can be recovered symmetrically from Privileges and Immunities.
* **Proof Mechanics (How)**: Unfolding definitions and applying `dual_involution` and `not_M3_involutive`.

---

### 6.5. Theorem Group 3: Axiom D Soundness & Jural Incompatibility

#### `theorem_axiom_d_duty`
```text
Theorem theorem_axiom_d_duty:
  ∀ jur ∈ Jurisdiction, ConsistentJurisdiction(jur) ⟹
  ∀ α ∈ Action, ∀ A B ∈ Agent,
  and_K(if Duty(α, A, B, jur) == M3.T then M3.T else M3.F,
        if Duty(negate(α), A, B, jur) == M3.T then M3.T else M3.F) = M3.F
```
* **Jurisprudential Rationale (Why)**: Proves that in a consistent jurisdiction, simultaneous affirmative duty and duty to refrain is impossible (Axiom D: ¬(O(α) ∧ O(negate(α)))).
* **Proof Mechanics (How)**: Directly instantiates the deontic consistency clause of the `ConsistentJurisdiction` hypothesis and performs exhaustive evaluation across truth values in `M3`.

#### `theorem_axiom_d_power`
```text
Theorem theorem_axiom_d_power:
  ∀ jur ∈ Jurisdiction, ConsistentJurisdiction(jur) ⟹
  ∀ α ∈ Action, ∀ A B ∈ Agent,
  and_K(if Power(α, A, B, jur) == M3.T then M3.T else M3.F,
        if Power(α, A, B, jur) == M3.F then M3.T else M3.F) = M3.F
```
* **Jurisprudential Rationale (Why)**: An institutional act cannot be simultaneously empowered (`T`) and revoked/breached (`F`).
* **Proof Mechanics (How)**: Directly instantiates the competence consistency clause of `ConsistentJurisdiction`.

#### `claim_privilege_incompatibility` & `power_disability_incompatibility`
```text
Theorem claim_privilege_incompatibility:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  ¬ (Claim(α, B, A, jur) = M3.T ∧ Privilege(negate(α), A, B, jur) = M3.T)

Theorem power_disability_incompatibility:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  ¬ (Power(α, A, B, jur) = M3.T ∧ Disability(α, A, B, jur) = M3.T)
```
* **Jurisprudential Rationale (Why)**: Proves that an active claim excludes a counterparty's privilege to do the dual action, and an active power excludes a counterparty disability.
* **Proof Mechanics (How)**: Unfolds definitions, rewrites involutions, and derives a contradiction from the impossibility of `M3.T = M3.F`.

---

### 6.6. Theorem Group 4: Conflict Scoping, Modality Isolation & Non-Self-Defeat

#### `isolation_modality`
```text
Theorem isolation_modality:
  ∀ r₁ r₂ ∈ Rule, r₁.modality ≠ r₂.modality ⟹ Conflicts(r₁, r₂) = false
```
* **Jurisprudential Rationale (Why)**: First-order conduct duties and second-order institutional powers belong to disjoint normative categories; they can never conflict.
* **Proof Mechanics (How)**: Evaluates `Conflicts`, rewrites the modality equality check to `false`, and simplifies.

#### `isolation_action` (Forrester Shield)
```text
Theorem isolation_action:
  ∀ r₁ r₂ ∈ Rule,
  ¬ (r₁.action ≡_Σ r₂.action) ∧ ¬ (r₁.action ≡_Σ negate(r₂.action)) ⟹
  Conflicts(r₁, r₂) = false
```
* **Jurisprudential Rationale (Why)**: Rules commanding distinct non-dual actions never defeat each other. Solves the Forrester "Gentle Murder" paradox: an obligation to do a remedial act does not defeat or conflict with the prohibition of the primary act.
* **Proof Mechanics (How)**: Unfolds `Conflicts`, proves the action equivalence checks evaluate to `false`, and simplifies.

#### `non_self_defeat`
```text
Theorem non_self_defeat: ∀ r ∈ Rule, Conflicts(r, r) = false
```
* **Jurisprudential Rationale (Why)**: No legal rule can conflict with or defeat itself.
* **Proof Mechanics (How)**: Unfolds `Conflicts` and rewrites using the action non-self-duality theorem via `action_not_self_dual_bool`.

---

### 6.7. Theorem Group 5: Deontic Paradox Dissolution (Ross & Competence Shields)

#### `theorem_ross_shield_duty`
```text
Theorem theorem_ross_shield_duty:
  ∃ X Y ∈ Action, ∃ A B ∈ Agent, ∃ jur ∈ Jurisdiction,
  Duty(elective(X, Y), A, B, jur) ≠ or_K(Duty(X, A, B, jur), Duty(Y, A, B, jur))
```
* **Jurisprudential Rationale (Why)**: Dissolves Ross's Paradox (*"If you ought to mail a letter, you ought to mail or burn it"*). In H-KM3, alternative conduct `X ⊕ Y` is an algebraic term in `Σ`, not a logical disjunction of norms. Having a duty to do `X` does not entail a duty over `X ⊕ Y`.
* **Proof Mechanics (How)**: Constructively witnesses a model jurisdiction containing an obligation for `X`, demonstrating `Duty(elective(X, Y)) = M3.U` while `or_K(Duty(X), Duty(Y)) = M3.T`.

#### `theorem_ross_shield_power`
```text
Theorem theorem_ross_shield_power:
  ∃ X Y ∈ Action, ∃ A B ∈ Agent, ∃ jur ∈ Jurisdiction,
  Power(elective(X, Y), A, B, jur) ≠ or_K(Power(X, A, B, jur), Power(Y, A, B, jur))
```
* **Jurisprudential Rationale (Why)**: The Competence Shield. Legal power to exercise an elective portfolio does not reduce to the disjunction of powers over individual atomic acts.
* **Proof Mechanics (How)**: Constructively witnesses a model jurisdiction with power over `X`, demonstrating divergence between the elective action query and disjunctive evaluation.

---

### 6.8. Theorem Group 6: Compositional Jural Distributions over Action Algebra

#### `claim_joint_distribution` & `privilege_elective_distribution`
```text
Theorem claim_joint_distribution:
  ∀ X Y ∈ Action, ∀ B A ∈ Agent, ∀ jur ∈ Jurisdiction,
  Claim(joint(X, Y), B, A, jur) = and_K(Claim(X, B, A, jur), Claim(Y, B, A, jur))

Theorem privilege_elective_distribution:
  ∀ X Y ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  Privilege(elective(X, Y), A, B, jur) =
  not_M3(and_K(Duty(negate(X), A, B, jur), Duty(negate(Y), A, B, jur)))
```
* **Jurisprudential Rationale (Why)**: Claims over concurrent conduct distribute homomorphically. Privilege over an elective act (`X ⊕ Y`) requires not having a simultaneous duty to refrain from both `X` and `Y`.
* **Proof Mechanics (How)**: Unfolds definitions, applies action De Morgan duality (`negate(elective(X, Y)) ≡_Σ joint(negate(X), negate(Y))`), and invokes the conjunction product homomorphism.

#### `privilege_joint_non_distributivity`
```text
Theorem privilege_joint_non_distributivity:
  ∃ X Y ∈ Action, ∃ A B ∈ Agent, ∃ jur ∈ Jurisdiction,
  Privilege(joint(X, Y), A, B, jur) ≠ and_K(Privilege(X, A, B, jur), Privilege(Y, A, B, jur))
```
* **Jurisprudential Rationale (Why)**: Having the liberty to do `X` and the liberty to do `Y` does not imply the liberty to do both concurrently `X ⊗ Y` (e.g., driving and drinking).
* **Proof Mechanics (How)**: Constructive counter-model witnessing the failure of naive conjunction distribution for privileges.

#### `immunity_elective_non_distributivity`
```text
Theorem immunity_elective_non_distributivity:
  ∃ X Y ∈ Action, ∃ B A ∈ Agent, ∃ jur ∈ Jurisdiction,
  Immunity(elective(X, Y), B, A, jur) ≠ not_M3(and_K(Power(X, A, B, jur), Power(Y, A, B, jur)))
```
* **Jurisprudential Rationale (Why)**: Immunity against an elective institutional transformation cannot be decomposed into a simple conjunction of atomic powers.
* **Proof Mechanics (How)**: Constructive counter-model verifying non-distributivity over elective transitions.

---

### 6.9. Theorem Group 7: Institutional Nullity & Operational Termination

#### `hartian_institutional_nullity`
```text
Theorem hartian_institutional_nullity:
  ∀ {σ : Type}, ∀ Δ : Action × Agent × Agent × Jurisdiction × σ → σ,
  (∀ α obl oblg jur st, Power(α, obl, oblg, jur) ≠ M3.T ⟹ Δ(α, obl, oblg, jur, st) = st) ⟹
  ∀ α A B jur st, Power(α, A, B, jur) ≠ M3.T ⟹ Δ(α, A, B, jur, st) = st
```
* **Jurisprudential Rationale (Why)**: Formalizes H.L.A. Hart's doctrine of *Institutional Nullity*. When an agent acts without secondary legal power (`Power ≠ M3.T`), their action is not a contractual breach (`F`), but an institutional nullity—a complete identity transformation on state `st`.
* **Proof Mechanics (How)**: Direct application of the institutional state transition guard hypothesis.

#### `duty_eval_terminates` & `power_eval_terminates`
```text
Theorem duty_eval_terminates:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  ∃ result ∈ M3, Duty(α, A, B, jur) = result

Theorem power_eval_terminates:
  ∀ α ∈ Action, ∀ A B ∈ Agent, ∀ jur ∈ Jurisdiction,
  ∃ result ∈ M3, Power(α, A, B, jur) = result
```
* **Jurisprudential Rationale (Why)**: Dynamic evaluation of Hohfeldian relations is total; every legal query terminates with a definite value in `M3`.
* **Proof Mechanics (How)**: Follows from well-founded induction on the acyclic extended dependency graph `G*` over finite rule sets.

---

### 6.10. Theorem Group 8: Structural Well-Formedness Corollaries

The following corollaries are direct projections of the consolidated invariants (`Jurisdiction_WF`):

#### `preemption_decidability` (Corollary 1)
```text
Theorem preemption_decidability:
  ∀ jur ∈ Jurisdiction, Jurisdiction_WF(jur) ⟹
  ∀ r₁ r₂ ∈ jur.rules, (r₁ ≠ r₂ ∧ Conflicts(r₁, r₂) = true) ⟹
  (HasPrecedenceOver(r₁, r₂, jur, jur) = true ⊻ HasPrecedenceOver(r₂, r₁, jur, jur) = true)
```
* **Jurisprudential Rationale (Why)**: Antinomic ties between conflicting rules are impossible in well-formed legal orders.

#### `no_direct_dependency_cycle` (Corollary 2)
```text
Theorem no_direct_dependency_cycle:
  ∀ jur ∈ Jurisdiction, Jurisdiction_WF(jur) ⟹
  ∀ r ∈ jur.rules, ¬ RuleDependsOn(jur)(r, r)
```
* **Jurisprudential Rationale (Why)**: Direct self-referential circularity (a rule conditioning on its own detached consequence) is impossible.
* **Proof Mechanics (How)**: Follows immediately from the base case of the `AcyclicNormativeDependencies` invariant clause.

#### `no_mutual_dependency_cycle` (Corollary 3) & `defeat_prerequisite_loop_impossible` (Corollary 4)
```text
Theorem no_mutual_dependency_cycle:
  ∀ jur ∈ Jurisdiction, Jurisdiction_WF(jur) ⟹
  ∀ r₁ r₂ ∈ jur.rules, RuleDependsOn(jur)(r₁, r₂) ∧ RuleDependsOn(jur)(r₂, r₁) ⟹ False

Theorem defeat_prerequisite_loop_impossible:
  ∀ jur ∈ Jurisdiction, Jurisdiction_WF(jur) ⟹
  ∀ r₁ r₂ ∈ jur.rules,
  (RuleDependsOn_Defeat(r₁, r₂) ∧ RuleDependsOn_Prereq(r₂, r₁)) ⟹ False
```
* **Jurisprudential Rationale (Why)**: No two rules can cross-depend on each other, and a defeater rule cannot depend upon the very subordinate rule it defeats.
* **Proof Mechanics (How)**: Chains dependencies via transitivity of transitive closure to construct a 2-cycle, which directly violates the `AcyclicNormativeDependencies` invariant.

---

### 6.11. Theorem Group 9: Truth Tables & Classical Preemption

#### `lex_superior_preemption` & `lex_specialis_preemption`
```text
Theorem lex_superior_preemption:
  ∀ r₁ r₂ ∈ Rule, ∀ j₁ j₂ ∈ Jurisdiction,
  Priority.gt(j₁.priority, j₂.priority) = true ⟹
  HasPrecedenceOver(r₁, r₂, j₁, j₂) = true

Theorem lex_specialis_preemption:
  ∀ r₁ r₂ ∈ Rule, ∀ jur ∈ Jurisdiction,
  Priority.gt(r₁.priority, r₂.priority) = true ⟹
  HasPrecedenceOver(r₁, r₂, jur, jur) = true
```
* **Jurisprudential Rationale (Why)**: Proves that jurisdictional constitutional rank strictly dominates local rule rank (*Lex Superior*), and intra-jurisdictional priority governs within equal jurisdictional rank (*Lex Specialis*).
* **Proof Mechanics (How)**: Case analysis on the hierarchical definition of `HasPrecedenceOver` and the irreflexivity of strict discrete priority ordering.

#### `demorgan_and_K` & `demorgan_or_K`
```text
Theorem demorgan_and_K: ∀ p q ∈ M3, not_M3(and_K(p, q)) = or_K(not_M3(p), not_M3(q))
Theorem demorgan_or_K: ∀ p q ∈ M3, not_M3(or_K(p, q)) = and_K(not_M3(p), not_M3(q))
```
* **Jurisprudential Rationale (Why)**: De Morgan's laws hold symmetrically across Strong Kleene 3-valued truth lattices.
* **Proof Mechanics (How)**: Exhaustive truth table verification over all 9 combinations in `M3 × M3`.

---

## 7. Connectives, Defeasibility & Kleene Truth Tables

### 7.1. The Root Primitive: McCarthy Sequential Conditional (`cond`)
```text
cond : M3 × M3 × M3 → M3
cond(T, t, _) ≡ t
cond(F, _, f) ≡ f
cond(U, _, _) ≡ U
```

#### Jurisprudential Rationale for `cond`:
Contract drafting is fundamentally conditional:
`cond(ConditionPrecedent, ObligationConsequence, FallbackOrExcused)`
* If the condition is verified (`T`), the primary consequence `t` attaches.
* If the condition fails (`F`), the fallback or penalty consequence `f` attaches.
* If the condition is unverified, pending, or sub judice (`U`), the entire clause remains dormant (`U`).

This shields contracts from the paradoxes of material implication (such as ex falso quodlibet, where a false antecedent implies anything). Standard contractual conditions precedent without explicit fallback clauses are instantiated as `cond(Condition, Consequence, M3.U)`.

### 7.2. Circumscriptive Rule Defeat & The Principle of Revival (`IsDefeated`)
A rule `r` is defeated in jurisdiction `jur` if and only if there exists a higher-precedence conflicting rule `r'` that is *itself effectively active* (both prerequisite-satisfied and undefeated). This mechanizes the classical jurisprudential **Principle of Revival / Repristination** (preventing void rules from acting as "zombie defeaters" against baseline obligations):
```text
IsDefeated(r : Rule, jur : Jurisdiction) : M3 ≡
  ⋁^K { EffectiveCondition(r', jur) | r' ∈ jur.rules,
        HasPrecedenceOver(r', r, jur, jur) = true ∧ Conflicts(r', r) = true }

EffectiveCondition(r : Rule, jur : Jurisdiction) : M3 ≡
  and_K(ElementsSatisfied(r, jur), not_M3(IsDefeated(r, jur)))
```

### 7.3. Complete Connective Truth Table

| p | q | not_M3(p) | and_K(p, q) | or_K(p, q) | cond(p, q, U) |
| :-: | :-: | :-: | :-: | :-: | :-: |
| **T** | **T** | **F** | **T** | **T** | **T** |
| **T** | **F** | **F** | **F** | **T** | **F** |
| **T** | **U** | **F** | **U** | **T** | **U** |
| **F** | **T** | **T** | **F** | **T** | **U** |
| **F** | **F** | **T** | **F** | **F** | **U** |
| **F** | **U** | **T** | **F** | **U** | **U** |
| **U** | **T** | **U** | **U** | **T** | **U** |
| **U** | **F** | **U** | **F** | **U** | **U** |
| **U** | **U** | **U** | **U** | **U** | **U** |

---

## 8. Theoretical Computational Complexity: O(N²) Bound

The theoretical upper bound on both **Static Well-Formedness Validation** and **Dynamic Normative Detachment** is strictly **O(N²)**, where N is the number of rules in a jurisdiction.

### 8.1. Parameterization and Cost Model
* **N = |jur.rules|**: Total rules in `jur`.
* **K = max_{r ∈ jur.rules} |r.elements|**: Maximum elements per rule checklist. Bounded drafting constant: K = O(1).
* **Action Normalization**: For a fixed signature Σ, ACNF reduction and semantic equivalence checks (`α ≡_Σ β`) execute in O(1) relative to N.

### 8.2. Static Validation Complexity: O(N²)
1. **Invariant 1 (Local Priority Injectivity)**: Pairwise priority checks across N rules execute in **O(N log N) ⊆ O(N²)**.
2. **Invariant 2 (Conflict Decidability)**: Evaluating `Conflicts(r₁, r₂)` across all unordered rule pairs inspects N(N - 1)/2 pairs in **O(N²)**.
3. **Invariant 3 (Acyclicity of G\*)**:
   * Prerequisite Edges: |E_prereq| ≤ K · N = O(N).
   * Defeat Edges: |E_defeat| ≤ N(N - 1)/2 = O(N²).
   * Total Graph Size: |V| = N, |E| ≤ O(N²).
   * Cycle Detection (Tarjan or Kahn): O(|V| + |E|) = **O(N²)**.

Sum of static checks: O(N log N) + O(N²) + O(N²) = **O(N²)**.

### 8.3. Dynamic Detachment Complexity: O(N²)
Because Invariant 3 guarantees that G\* is a Directed Acyclic Graph (DAG), execution admits an optimal dynamic programming schedule along a reverse topological ordering π:
1. **Topological Sort**: Computable in O(|V| + |E|) = O(N²).
2. **Bottom-Up Element Evaluation**: Visiting rules along π, evaluating `ElementsSatisfied(r)` reads precomputed prerequisite values in O(1). Across all N rules: N · O(K) = **O(N)**.
3. **Bottom-Up Defeat Evaluation**: Evaluating `IsDefeated(r)` inspects incoming defeat edges. Across the entire traversal:
   ∑_{r ∈ V} deg_in^defeat(r) = |E_defeat| ≤ **O(N²)**.
4. **Priority Supremum**: Scanning applicable active rules via argmax runs in **O(N)**.

Total dynamic detachment under memoization: O(N²) + O(N) + O(N²) + O(N) = **O(N²)**.

---

## 9. Consolidated Summary Table: Stratified Jurisprudence to Formal Logic

| Legal Concept | H-KM3 Formal Notation | Mathematical Status & Formal Semantics |
| :--- | :--- | :--- |
| **Non-Self-Duality** | `¬ (α ≡_Σ negate(α))` | **Proven Metatheorem (0 Axioms)**: Action parity valuation invariant proves non-identity of conduct and dual. |
| **Truth Lattice (M3)** | `{T, F, U}` | McCarthy definedness lattice: `T` = Active/Compliant, `F` = Breached/Revoked, `U` = Dormant/Excused. |
| **Agential Sort** | `Agent` | Open foundational sort of discrete legal persons with decidable identity. |
| **Agential Attribution**| `OptionAgent ::= None \| Some(A)` | Nullable attribution distinguishing impersonal events / acts of God (`None`) from deliberate conduct (`Some(A)`). |
| **Discrete Priority** | `Priority ≡ ℤ ∪ {+∞, -∞}` | Extended discrete integer ranks supporting boundary bounds `{+∞, -∞}`. |
| **Preemption Order** | `HasPrecedenceOver(r₁, r₂, j₁, j₂)` | Strict binary preemption relation: Lex Superior dominating Lex Specialis across or within jurisdictions. |
| **The Normative Order** | `Jurisdiction ≡ ⟨id, priority, rules⟩` | Autonomous formal legal order pairing a priority rank with an active rule set. |
| **Prerequisite Elements**| `Element` | Inductive prerequisite terms querying empirical conduct occurrences (`RequireAction`), powers (`RequirePower`), or duties (`RequireDuty`). |
| **Unified Rule Structure**| `Rule ≡ ⟨id, prio, elems, modality, action, obl, oblg, csq⟩` | Cartesian record attaching a Hohfeldian modality between parties for an action. |
| **Jural Modality** | `Modality ::= Duty \| Power` | Foundational sort distinguishing first-order conduct from second-order competence. |
| **Active Duty** | `Duty(α, A, B, jur) = T` | Inductively derived query evaluated across active rules and resolved via preemption maximal selection. |
| **Claim-Right** | `Claim(α, B, A, jur) ≡ Duty(...)` | Hohfeldian correlative theorem (Definitional equality). |
| **Privilege (Liberty)** | `Privilege(α, A, B, jur) ≡ not_M3(...)` | Hohfeldian opposite theorem: negation of duty to refrain (`negate(α)`) (Definitional equality). |
| **Legal Power** | `Power(α, A, B, jur) = T` | Derived second-order competence authorizing `A` to alter `B`'s status via `α`. |
| **Liability** | `Liability(α, B, A, jur) ≡ Power(...)` | Hohfeldian correlative theorem of power (Definitional equality). |
| **Immunity Shield** | `Immunity(α, B, A, jur) ≡ not_M3(...)` | Hohfeldian opposite theorem of liability: absence of counterparty power (Definitional equality). |
| **Disability** | `Disability(α, A, B, jur) ≡ Immunity(...)` | Hohfeldian correlative theorem of immunity (Definitional equality). |
| **Duty Product Homomorphism**| `Duty(joint) = and_K(...)` | **Theorem 1A**: Conjunction product homomorphism over concurrent conduct (Definitional equality). |
| **Power Product Homomorphism**| `Power(joint) = and_K(...)` | **Theorem 1B**: Conjunction product homomorphism over concurrent competence (Definitional equality). |
| **Action Equivalence** | `α ≡_Σ β : Bool` | Decidable Boolean check deciding congruence under the ACI equational theory. |
| **Conflict Scoping** | `Conflicts(r₁, r₂ : Rule) : Bool` | Pairwise boolean filter isolating preemption to identical modalities, parties, and conflicting actions or consequences. |
| **Remedial Independence**| `isolation_action` | Theorem: Secondary remedial sanctions never defeat primary conduct terms (Forrester Shield). |
| **Modality Isolation** | `isolation_modality` | Theorem: Primary conduct duties and secondary competence powers never enter mutual conflict. |
| **Non-Self-Defeat** | `non_self_defeat` | Theorem: Proves `Conflicts(r, r) = false` via action non-self-duality. |
| **Circumscriptive Defeat** | `IsDefeated(r, jur) = T` | Preemptive defeater suppressing an obligation to `U`. Enforces the Principle of Revival: a void/defeated rule loses all defeating efficacy against subordinate baselines. |
| **The Ross Shield** | `Duty(elective) ≠ or_K(...)` | Theorem: Decouples alternative action algebra from logical disjunction, dissolving Ross's Paradox. |
| **Hartian Nullity** | `hartian_institutional_nullity` | Theorem: Unauthorized exercise of secondary power strictly yields an identity transformation on state. |
| **Axiom D Consistency** | `ConsistentJurisdiction(jur)` | Theorem: Provable absence of normative contradictions across all well-formed jurisdictions. |