# The H-KM3 Calculus Relational Type System (Formal Specification)

---

## 1. The Core Ground Types and Ground Signature Registry

The H-KM3 universe is formalized as an uninterpreted, constructive, multi-sorted relational calculus. All terms, sorting rules, and evaluation judgments are defined over a base signature $\Sigma_{\text{base}}$ within an intuitionistic meta-theory.

### Single-Snapshot Semantics and Normative Neutrality

H-KM3 represents the legal position at **one exact snapshot moment in time**.
At that moment, the observation function $\operatorname{observe}:\operatorname{Action}\to\operatorname{Bool}$
returns whether each action has occurred. The eight public Hohfeldian relations
likewise have binary legal-position values. An invalid or unsuccessful
evaluation is reported separately; it is not a legal position.

A later moment is represented by a new snapshot with a new observation
function. For example, a rule conditioned on an event is dormant when
$\operatorname{observe}(\alpha)=\mathbf F$ and can become active when the
action switch is $\mathbf T$ in the new snapshot. H-KM3 does not itself
advance time.

For example, if $J_0$ contains the condition
$\operatorname{RequireAction}(\alpha,\text{true})$ and
$J_0.\operatorname{observe}(\alpha)=\text{false}$, the condition is not
satisfied. A later snapshot $J_1$ can retain the same rules while setting
$J_1.\operatorname{observe}(\alpha)=\text{true}$; the condition then becomes
satisfied. All references to $\alpha$ in either snapshot use its one
observation function.

The theorem `observation_switch_can_activate_duty` constructively witnesses
two snapshots with identical jurisdiction identifier, priority, and rules: the
first observes the trigger as false and has no established duty, while the
second observes the same trigger as true and has the duty.

The calculus is normatively neutral: silence about an action does not
automatically establish a privilege or an immunity. A normative order may
instead include a user-authored rule at priority $\mathrm{negInf}$ denying a
duty to refrain, thereby establishing a defeasible default privilege. Local
priority injectivity permits at most one distinct rule at that exact rank;
the existing rule language does not provide a blanket rule over all actions.

**Reading convention:** $\mathcal M_3$ and its connectives below describe
abstract defeasible inference, not the input or output truth sort.

### 1.1. Foundational Sort Formation

```text
──────────────────────── (Agent-Sort) ───────────────────────────── (OptionAgent-Sort)
 ⊢ Agent : Sort ⊢ OptionAgent : Sort

──────────────────────── (M3-Sort) ───────────────────────────── (Modality-Sort)
 ⊢ M3 : Sort ⊢ Modality : Sort

──────────────────────── (Priority-Sort) ───────────────────────────── (Action-Sort)
 ⊢ Priority : Sort ⊢ Action : Sort

──────────────────────── (Element-Sort) ───────────────────────────── (Rule-Sort)
 ⊢ Element : Sort ⊢ Rule : Sort

──────────────────────── (Jurisdiction-Sort) ───────────────────────────── (Bool-Sort)
 ⊢ Jurisdiction : Sort ⊢ Bool : Sort
```

#### Ontological and Type-Theoretic Sort Semantics

* **`Agent`**: The open, uninterpreted foundational sort of discrete legal persons:
 $$\text{Agent} \quad \text{equipped with decidable identity} \quad (=) : \text{Agent} \times \text{Agent} \to \text{Bool}$$
 * *Ontological & Type-Theoretic Rationale*: `Agent` is defined as an open sort rather than a closed inductive enumeration. In legal ontology, personhood is an open-world category admitting natural persons, corporate entities, sovereign states, and autonomous institutions. Decidability of identity guarantees that counterparty attribution in directed legal relations is always computable without committing to an arbitrary, hardcoded list of entities.
* **`OptionAgent`**: The nullable agential attribution sort:
 $$\text{OptionAgent} ::= \text{None} \mid \text{Some}(\text{agent} : \text{Agent})$$
 * *Jurisprudential & Ontological Rationale*: Conduct in a legal calculus is not restricted to deliberate human action. Many legally operative occurrences are impersonal events, natural contingencies, passage of time, market fluctuations, or *force majeure* ("Acts of God").
 * When $\text{actor} = \text{None}$: The conduct term denotes an impersonal natural event, objective occurrence, or external boundary trigger that occurs without deliberate agential causality.
 * When $\text{actor} = \text{Some}(A)$: The conduct term denotes personal agential conduct attributed specifically to legal person $A$ (*intuitu personae*).
 * This nullable attribution allows the same action algebra $\Sigma$ to govern both physical human performances and impersonal boundary conditions triggering legal consequences, preventing the need for two disjoint action algebras.
* **`M3`**: The three-valued domain of defeasible normative inference:
 $$\mathcal{M}_3 = {\mathbf{T}, \mathbf{F}, \mathbf{U}}$$
 * $\mathbf{T}$ = An effective rule affirms the relation
 * $\mathbf{F}$ = An effective rule denies the relation
 * $\mathbf{U}$ = No effective rule determines the relation (abstention)
 * *Lattice Information Order*: Directed information order $\mathbf{U} \sqsubseteq \mathbf{T}$ and $\mathbf{U} \sqsubseteq \mathbf{F}$, with $\mathbf{T}$ and $\mathbf{F}$ flat and mutually inconsistent.
 * *Jurisprudential Rationale*: A dormant condition must not be mistaken for an effective rule denying a relation. $\mathcal{M}_3$ distinguishes an express normative denial ($\mathbf{F}$) from abstention ($\mathbf{U}$), while the final question of whether a relation is established remains binary.
* **`Modality`**: The fundamental Hohfeldian relational sort:
 $$\text{Modality} ::= \text{Duty} \mid \text{Power}$$
 * *Jurisprudential Rationale*: Enforces the strict demarcation between First-Order Conduct Relations (duties governing physical action and forbearance) and Second-Order Competence Relations (powers authorizing the alteration of legal status and institutional relationships), following Wesley Newcomb Hohfeld and H.L.A. Hart.
* **`Priority`**: The discrete extended integer priority rank sort:
 $$\text{Priority} ::= \text{negInf} \mid \text{fin}(\text{val} : \mathbb{Z}) \mid \text{posInf} \quad (\text{representing } \mathbb{Z} \cup {+\infty, -\infty})$$
 * *Order Structure*: Linearly ordered chain: $\text{negInf} < \text{fin}(z_1) < \text{fin}(z_2) < \text{posInf}$ whenever $z_1 < z_2$ in $\mathbb{Z}$.
 * *Jurisprudential Rationale*: Legal hierarchies require both discrete, incremental ranking (*Lex Specialis*) and absolute constitutional boundaries (*Lex Superior*). Extended discrete integers allow constitutional guarantees to be anchored at $\text{posInf}$ (un-preemptible) and base default assumptions at $\text{negInf}$ (universally subordinate).
* **`Action`**: Primitive and composite conduct terms belonging to the inductive term algebra $\Sigma / \equiv_\Sigma$, quotiented by the equational theory of concurrent and alternative conduct.
 * *Algebraic Rationale*: Physical acts and institutional legal transactions are terms in an algebraic structure rather than propositions. This shields the calculus from classic deontic paradoxes that occur when actions are conflated with logical propositions.
* **`Element`**: The inductive prerequisite sort querying boundary signals, powers, or duties.
 * *Stratification Rationale*: Prerequisites are partitioned into three explicit constructors to cleanly separate external empirical observations from internal, recursive legal evaluations, preventing circular dynamic loops.
* **`Rule`**: A Cartesian record pairing an identifier, an intra-jurisdiction priority, a finite set of prerequisite elements, a jural modality, an action term, a directed agential pair (`obligor`, `obligee`), and a binary normative consequence.
* **`Jurisdiction`**: An immutable snapshot pairing a system identifier, a base priority, a rule set, and an observation function $\operatorname{observe}:\operatorname{Action}\to\operatorname{Bool}$.
* **`Bool`**: The binary sort ${\text{true}, \text{false}}$ for observations, rule consequences, and final legal positions, as well as decidable predicates such as `Conflicts`.

---

### 1.2. The Ground Function Signature Registry

#### Priority Ordering & Rule Preemption
* $\text{RulesOf} : \text{Jurisdiction} \to \text{Set } \text{Rule}$
* $\text{JurisdictionPriorityOf} : \text{Jurisdiction} \to \text{Priority}$
* $\text{HasPrecedenceOver} : \text{Rule} \times \text{Rule} \times \text{Jurisdiction} \times \text{Jurisdiction} \to \text{Bool}$ *(Strict Preemption Order)*
* **Rule Property Projection Invariant**: All rule-level properties are accessed strictly via direct Cartesian record projections ($r.\text{id}, r.\text{priority}, r.\text{elements}, r.\text{modality}, r.\text{action}, r.\text{obligor}, r.\text{obligee}, r.\text{consequence}$).

#### Action Algebra, Duality & Equational Equivalence
* $\text{atomPos} : \text{String} \times \text{OptionAgent} \to \text{Action}$
* $\text{atomNeg} : \text{String} \times \text{OptionAgent} \to \text{Action}$
* $\text{joint} : \text{Action} \times \text{Action} \to \text{Action} \quad (\alpha \otimes \beta)$
* $\text{elective} : \text{Action} \times \text{Action} \to \text{Action} \quad (\alpha \oplus \beta)$
* $\text{negate} : \text{Action} \to \text{Action} \quad (\sim\alpha)$
* $(\equiv_\Sigma) : \text{Action} \times \text{Action} \to \text{Bool} \quad (\text{Decidable Semantic Action Congruence})$

#### Element Constructors & Satisfaction Evaluators
* $\text{observe} : \text{Action} \to \text{Bool}$ *(supplied for each snapshot)*
* $\text{RequireAction} : \text{Action} \times \text{Bool} \to \text{Element}$
* $\text{RequireDuty} : \text{Action} \times \text{Agent} \times \text{Agent} \times \text{Bool} \to \text{Element}$
* $\text{RequirePower} : \text{Action} \times \text{Agent} \times \text{Agent} \times \text{Bool} \to \text{Element}$
* $\text{CheckElement} : \text{Element} \times \text{Jurisdiction} \to \operatorname{Result}(\text{Bool})$
* $\text{ElementsSatisfied}$ denotes the abstract satisfaction of a rule's checklist.

#### Abstract M3 Logic, Defeat & Connectives
* $\text{cond} : \mathcal{M}_3 \times \mathcal{M}_3 \times \mathcal{M}_3 \to \mathcal{M}_3 \quad (\text{McCarthy Sequential Conditional})$
* $\text{not\_M3} : \mathcal{M}_3 \to \mathcal{M}_3 \quad (\text{Universal Involutive Monotonic Negation})$
* $\text{and\_K} : \mathcal{M}_3 \times \mathcal{M}_3 \to \mathcal{M}_3 \quad (\text{Strong Kleene Symmetric Conjunction})$
* $\text{or\_K} : \mathcal{M}_3 \times \mathcal{M}_3 \to \mathcal{M}_3 \quad (\text{Strong Kleene Symmetric Disjunction})$
* $\text{and\_K\_all} : \text{Set } \mathcal{M}_3 \to \mathcal{M}_3 \quad (\bigwedge^K)$
* $\text{or\_K\_all} : \text{Set } \mathcal{M}_3 \to \mathcal{M}_3 \quad (\bigvee^K)$
* $\text{Conflicts} : \text{Rule} \times \text{Rule} \to \text{Bool} \quad (\text{Decidable Pairwise Incompatibility})$
* $\text{IsDefeated} : \text{Rule} \times \text{Jurisdiction} \to \mathcal{M}_3 \quad (\text{Circumscriptive Defeater Operator})$
* $\text{EffectiveCondition} : \text{Rule} \times \text{Jurisdiction} \to \mathcal{M}_3 \quad (\text{Defeasible Dynamic Antecedent})$

Two rules conflict only if their modality and parties agree and either their
equivalent actions have opposite binary consequences, or both affirm duties
for dual actions. A denial of a duty does not by itself conflict with an
affirmative duty for its dual; dual-action powers are not automatically
incompatible.

#### First-Order Jural Relations (Conduct)
* $\text{Duty},\text{Claim},\text{Privilege},\text{NoRight} :
  \text{Action} \times \text{Agent} \times \text{Agent} \times \text{Jurisdiction} \to \operatorname{Result}(\text{Bool})$

#### Second-Order Jural Relations (Competence)
* $\text{Power},\text{Liability},\text{Immunity},\text{Disability} :
  \text{Action} \times \text{Agent} \times \text{Agent} \times \text{Jurisdiction} \to \operatorname{Result}(\text{Bool})$

$\operatorname{Result}(\text{Bool})$ distinguishes successful binary positions
from evaluation errors; errors do not denote $\mathbf F$.

#### Static Validation & Meta-Predicates
* $\text{Jurisdiction\_WF} : \text{Jurisdiction} \to \text{Prop} \quad (\text{Theoretical Structural Well-Formedness})$
* $\text{ConsistentJurisdiction} : \text{Jurisdiction} \to \text{Prop} \quad (\text{Axiom D Consistency})$

---

## 2. Structural Typing of `Element`, `Rule`, and `Jurisdiction`

### 2.1. The Legal Element Sort (`Element`)

```text
Γ ⊢ act : Action Γ ⊢ exp : Bool
───────────────────────────────────────────────────────────── (Elem-Action)
 Γ ⊢ RequireAction(act, exp) : Element

Γ ⊢ act : Action Γ ⊢ obl : Agent Γ ⊢ oblg : Agent Γ ⊢ exp : Bool
──────────────────────────────────────────────────────────────────────── (Elem-Duty)
 Γ ⊢ RequireDuty(act, obl, oblg, exp) : Element

Γ ⊢ act : Action Γ ⊢ obl : Agent Γ ⊢ oblg : Agent Γ ⊢ exp : Bool
──────────────────────────────────────────────────────────────────────── (Elem-Power)
 Γ ⊢ RequirePower(act, obl, oblg, exp) : Element
```

#### Denotational Big-Step Evaluation Judgments for Elements:

$$\langle jur, \sigma \rangle \vdash e \Downarrow v \in \text{Bool}$$

```text
 observe(act) = exp
──────────────────────────────────────────────────────────────────────────────────────── (Eval-ElemAct-Match)
 ⟨jur, σ⟩ ⊢ RequireAction(act, exp) ⇓ true

 observe(act) ≠ exp
──────────────────────────────────────────────────────────────────────────────────────── (Eval-ElemAct-Mismatch)
 ⟨jur, σ⟩ ⊢ RequireAction(act, exp) ⇓ false

 ⟨jur, σ⟩ ⊢ Duty(act, obl, oblg) ⇓ actual actual = exp
──────────────────────────────────────────────────────────────────────── (Eval-ElemDuty-Match)
 ⟨jur, σ⟩ ⊢ RequireDuty(act, obl, oblg, exp) ⇓ true

 ⟨jur, σ⟩ ⊢ Duty(act, obl, oblg) ⇓ actual actual ≠ exp
──────────────────────────────────────────────────────────────────────── (Eval-ElemDuty-Mismatch)
 ⟨jur, σ⟩ ⊢ RequireDuty(act, obl, oblg, exp) ⇓ false

 ⟨jur, σ⟩ ⊢ Power(act, obl, oblg) ⇓ actual actual = exp
──────────────────────────────────────────────────────────────────────── (Eval-ElemPower-Match)
 ⟨jur, σ⟩ ⊢ RequirePower(act, obl, oblg, exp) ⇓ true

 ⟨jur, σ⟩ ⊢ Power(act, obl, oblg) ⇓ actual actual ≠ exp
──────────────────────────────────────────────────────────────────────── (Eval-ElemPower-Mismatch)
 ⟨jur, σ⟩ ⊢ RequirePower(act, obl, oblg, exp) ⇓ false
```

#### Aggregate Element Checklist Satisfaction:

$$\langle jur, \sigma \rangle \vdash \text{ElementsSatisfied}(r) \Downarrow v \in \text{Bool}$$

```text
 ∀ e_i ∈ r.elements, ⟨jur, σ⟩ ⊢ e_i ⇓ v_i
──────────────────────────────────────────────────────────────────────── (Eval-RuleElements)
 ⟨jur, σ⟩ ⊢ ElementsSatisfied(r) ⇓ ⋀ { v_i }
```
*(An unconditional rule with $r.\text{elements} = \emptyset$ yields $\bigwedge \emptyset = \text{true}$).*

---

### 2.2. The `Rule` Cartesian Record Sort

```text
Γ ⊢ id : String Γ ⊢ prio : Priority Γ ⊢ elems : Set Element
Γ ⊢ mod : Modality Γ ⊢ act : Action Γ ⊢ obl : Agent
Γ ⊢ oblg : Agent Γ ⊢ csq : Bool
──────────────────────────────────────────────────────────────────────────── (Rule-Intro)
 Γ ⊢ ⟨id, prio, elems, mod, act, obl, oblg, csq⟩ : Rule
```

---

### 2.3. The `Jurisdiction` Cartesian Record Sort

```text
Γ ⊢ id : String Γ ⊢ prio : Priority Γ ⊢ rules : Set Rule Γ ⊢ observe : Action → Bool
─────────────────────────────────────────────────────────────── (Jurisdiction-Intro)
 Γ ⊢ ⟨id, prio, rules, observe⟩ : Jurisdiction
```

---

## 3. Unified Specification of System Invariants

All validity guarantees in H-KM3 are formalized as structural typing judgments over legal orders. A legal order is structurally well-formed ($\vdash jur \ \mathbf{wf}$) and normatively consistent ($\vdash jur \ \mathbf{consistent}$) if and only if it satisfies four unified criteria:

```text
IntraJurisdictionRuleInjectivity(jur : Jurisdiction) : Prop ≡
 ∀ r₁ r₂ ∈ jur.rules, r₁ ≠ r₂ ⟹ r₁.priority ≠ r₂.priority

ConflictScopedGlobalInjectivity(jur : Jurisdiction) : Prop ≡
 ∀ r₁ r₂ ∈ jur.rules, (r₁ ≠ r₂ ∧ Conflicts(r₁, r₂) = true) ⟹
 (HasPrecedenceOver(r₁, r₂, jur, jur) = true ⊻ HasPrecedenceOver(r₂, r₁, jur, jur) = true)

AcyclicNormativeDependencies(jur : Jurisdiction) : Prop ≡
 ∀ r ∈ jur.rules, ¬ TransitiveClosure(RuleDependsOn(jur))(r, r)
```

```text
 IntraJurisdictionRuleInjectivity(jur)
 ConflictScopedGlobalInjectivity(jur)
 AcyclicNormativeDependencies(jur)
───────────────────────────────────────────── (Jurisdiction-WF-Intro)
 ⊢ jur wf
```

```text
 ⊢ jur wf
 ∀ α A B, ¬ (Duty(α, A, B, jur) = ok(true) ∧ Duty(negate(α), A, B, jur) = ok(true))
───────────────────────────────────────────────────────────────────────────── (ConsistentJurisdiction-Intro)
 ⊢ jur consistent
```

### Invariant 1: Local Priority Injectivity (`IntraJurisdictionRuleInjectivity`)
* **Formal Definition**: $\forall r_1 r_2 \in jur.\text{rules}, r_1 \neq r_2 \implies r_1.\text{priority} \neq r_2.\text{priority}$
* **Jurisprudential Rationale**: Prevents arbitrary, non-deterministic execution within a single contract or legal code (*Lex Specialis* injectivity). No two distinct rules in the same jurisdiction may occupy the same discrete priority rank.

### Invariant 2: Conflict-Scoped Global Injectivity / Preemption Decidability (`ConflictScopedGlobalInjectivity`)
* **Formal Definition**: $\forall r_1 r_2 \in jur.\text{rules}, (r_1 \neq r_2 \land \text{Conflicts}(r_1, r_2) = \text{true}) \implies (\text{HasPrecedenceOver}(r_1, r_2, jur, jur) = \text{true} \mathbin{\underline{\lor}} \text{HasPrecedenceOver}(r_2, r_1, jur, jur) = \text{true})$
* **Jurisprudential Rationale**: Eliminates normative antinomies. Whenever two rules genuinely conflict (commanding incompatible consequences or dual actions for the same parties and modality), their preemption order must strictly resolve the conflict. This guarantees that one rule unambiguously preempts the other via *Lex Superior* or *Lex Specialis*.

### Invariant 3: Acyclic Extended Normative Dependencies (`AcyclicNormativeDependencies`)
* **Formal Definition**: $\forall r \in jur.\text{rules}, \neg \text{TransitiveClosure}(\text{RuleDependsOn}(jur))(r, r)$
* **Extended Dependency Graph ($G^*$)**: The graph $G^* = (V, E)$ has vertices $V = jur.\text{rules}$ and directed edges $\text{RuleDependsOn}(jur)(r_1, r_2)$ formed by two distinct legal dependency mechanisms:

```text
r₁ ∈ jur.rules r₂ ∈ jur.rules RequireDuty(act, obl, oblg, exp) ∈ r₁.elements
r₂.modality = Modality.Duty r₂.action matches a constituent query of act
────────────────────────────────────────────────────────────────────────────────────── (Dep-Duty)
 RuleDependsOn(jur)(r₁, r₂)

r₁ ∈ jur.rules r₂ ∈ jur.rules RequirePower(act, obl, oblg, exp) ∈ r₁.elements
r₂.modality = Modality.Power r₂.action matches a constituent query of act
────────────────────────────────────────────────────────────────────────────────────── (Dep-Power)
 RuleDependsOn(jur)(r₁, r₂)

r₁ ∈ jur.rules r₂ ∈ jur.rules Conflicts(r₂, r₁) = true
HasPrecedenceOver(r₂, r₁, jur, jur) = true
────────────────────────────────────────────────────────────────────────────────────── (Dep-Defeat)
 RuleDependsOn(jur)(r₁, r₂)
```

* **Jurisprudential Rationale**: Excludes circular conditions and defeat-prerequisite loops from structurally well-formed legal orders.

### Invariant 4: Axiom D Normative Consistency (`ConsistentJurisdiction`)
* **Formal Definition**: $\vdash jur \ \mathbf{wf}$ holds, and $\forall \alpha A B, \neg (\text{Duty}(\alpha, A, B, jur) = \operatorname{ok}(\text{true}) \land \text{Duty}(\text{negate}(\alpha), A, B, jur) = \operatorname{ok}(\text{true}))$ (no simultaneous active duty to perform and refrain).
* **Jurisprudential Rationale**: Enforces classical Kantian consistency (*ought implies can*). This is a substantive consistency assumption in addition to structural well-formedness.

---

## 4. Action Term Algebra ($\Sigma$), Duality & Canonical Equivalence

Conduct terms belong to the free algebra `Action` quotiented by the equational congruence $\equiv_\Sigma$:

```text
Γ ⊢ name : String Γ ⊢ actor : OptionAgent
───────────────────────────────────────────── (Act-AtomPos)
 Γ ⊢ atomPos(name, actor) : Action

Γ ⊢ name : String Γ ⊢ actor : OptionAgent
───────────────────────────────────────────── (Act-AtomNeg)
 Γ ⊢ atomNeg(name, actor) : Action

Γ ⊢ α : Action Γ ⊢ β : Action
───────────────────────────────── (Act-Joint)
 Γ ⊢ joint(α, β) : Action

Γ ⊢ α : Action Γ ⊢ β : Action
───────────────────────────────── (Act-Elective)
 Γ ⊢ elective(α, β) : Action
```

### 4.1. Jural Dual Operator (Involution: `negate`)

The jural dual operator $\text{negate} : \text{Action} \to \text{Action}$ expresses contradictory conduct (performance versus refraining):

$$\text{negate}(\text{atomPos}(n, a)) \equiv \text{atomNeg}(n, a)$$
$$\text{negate}(\text{atomNeg}(n, a)) \equiv \text{atomPos}(n, a)$$
$$\text{negate}(\text{joint}(\alpha, \beta)) \equiv \text{elective}(\text{negate}(\alpha), \text{negate}(\beta))$$
$$\text{negate}(\text{elective}(\alpha, \beta)) \equiv \text{joint}(\text{negate}(\alpha), \text{negate}(\beta))$$

### 4.2. Action Equational Theory (ACI)

The action algebra is governed by Associativity, Commutativity, Idempotence, and De Morgan Duality:

```text
───────────────────────────── (ACI-Refl) ───────────────────────────────── (ACI-Dual-Invol)
 ⊢ α ≡_Σ α ⊢ negate(negate(α)) ≡_Σ α

 ⊢ α ≡_Σ β ⊢ α ≡_Σ β ⊢ β ≡_Σ γ
───────────────────────────── (ACI-Symm) ───────────────────────────────── (ACI-Trans)
 ⊢ β ≡_Σ α ⊢ α ≡_Σ γ

─────────────────────────────────────── (ACI-Comm-Joint)
 ⊢ joint(α, β) ≡_Σ joint(β, α)

─────────────────────────────────────── (ACI-Comm-Elect)
 ⊢ elective(α, β) ≡_Σ elective(β, α)

─────────────────────────────────────────────────────── (ACI-Assoc-Joint)
 ⊢ joint(joint(α, β), γ) ≡_Σ joint(α, joint(β, γ))

─────────────────────────────────────────────────────── (ACI-Assoc-Elect)
 ⊢ elective(elective(α, β), γ) ≡_Σ elective(α, elective(β, γ))

─────────────────────────────── (ACI-Idem-Joint)
 ⊢ joint(α, α) ≡_Σ α

─────────────────────────────── (ACI-Idem-Elect)
 ⊢ elective(α, α) ≡_Σ α

───────────────────────────────────────────────────────────────── (ACI-DeMorgan-Joint)
 ⊢ negate(joint(α, β)) ≡_Σ elective(negate(α), negate(β))

───────────────────────────────────────────────────────────────── (ACI-DeMorgan-Elect)
 ⊢ negate(elective(α, β)) ≡_Σ joint(negate(α), negate(β))
```

---

## 5. Dynamic Normative Detachment & Hohfeldian Relations

Normative detachment resolves the active legal state of a jurisdiction for a specific party, counterparty, action, and modality. Detachment operates via prioritized choice over the partially ordered set of non-defeated rules.

### 5.1. Big-Step Operational Detachment Semantics

In deontic logic, *detachment* is the step that turns conditional rules ("if $C$ holds, then $A$ owes $B$ duty $\alpha$") into an actual, live legal conclusion once the facts in $\sigma$ are known. Here, detachment breaks down any concurrent (`joint`) conduct into its components, filters the matching rules down to those whose prerequisites are all satisfied ($\mathbf{T}$) and that are not overridden by a higher-precedence rule ($\mathbf{F}$), and adopts the consequence of the single highest-priority surviving rule (or $\mathbf{U}$ if none survive).

The judgments $\mathcal D$ and $\mathcal P$ in this subsection are abstract
three-valued detachment judgments, not the binary public relations. An
effective rule with a false consequence actively denies a relation and can
defeat a lower-priority rule; an ineffective rule abstains. Boolean
prerequisite values and consequences are embedded as $\mathbf T$ or
$\mathbf F$ when used in these three-valued judgments.

$$\langle jur, \sigma \rangle \vdash \mathcal{D}(\alpha, A, B) \Downarrow v \in \mathcal{M}_3 \qquad \langle jur, \sigma \rangle \vdash \mathcal{P}(\alpha, A, B) \Downarrow v \in \mathcal{M}_3$$

Let the applicable candidate rule set for modality $m \in {\text{Duty}, \text{Power}}$ be:
$$R(m, \alpha, A, B, jur) \equiv { r \in jur.\text{rules} \mid r.\text{modality} = m \land r.\text{obligor} = A \land r.\text{obligee} = B \land (r.\text{action} \equiv_\Sigma \alpha) }$$

Let the active rule set be:
$$R_{\text{active}}(m, \alpha, A, B, jur, \sigma) \equiv { r \in R \mid \langle jur, \sigma \rangle \vdash \text{ElementsSatisfied}(r) \Downarrow \mathbf{T} \ \land \ \langle jur, \sigma \rangle \vdash \text{IsDefeated}(r) \Downarrow \mathbf{F} }$$

#### Detachment Inference Rules:

```text
 ⟨jur, σ⟩ ⊢ D(X, A, B) ⇓ v₁ ⟨jur, σ⟩ ⊢ D(Y, A, B) ⇓ v₂
─────────────────────────────────────────────────────────────────── (Detach-Duty-Joint)
 ⟨jur, σ⟩ ⊢ D(joint(X, Y), A, B) ⇓ and_K(v₁, v₂)

 ⟨jur, σ⟩ ⊢ P(X, A, B) ⇓ v₁ ⟨jur, σ⟩ ⊢ P(Y, A, B) ⇓ v₂
─────────────────────────────────────────────────────────────────── (Detach-Power-Joint)
 ⟨jur, σ⟩ ⊢ P(joint(X, Y), A, B) ⇓ and_K(v₁, v₂)

 R_active ≠ ∅ r_top = argmax_{HasPrecedenceOver} R_active r_top.consequence = v
─────────────────────────────────────────────────────────────────────────────────────── (Detach-Maximal)
 ⟨jur, σ⟩ ⊢ DetachedConsequence(R_active) ⇓ v

 R_active = ∅
─────────────────────────────────────────────────────────────────────────────────────── (Detach-Inactive)
 ⟨jur, σ⟩ ⊢ DetachedConsequence(R_active) ⇓ M3.U
```

### 5.2. Circumscriptive Rule Defeat & The Principle of Revival

A rule $r$ is defeated in jurisdiction $jur$ if and only if there exists a higher-precedence conflicting rule $r'$ that is *itself effectively active* (both prerequisite-satisfied and undefeated). This formalizes the classical jurisprudential **Principle of Revival / Repristination** (preventing void rules from acting as "zombie defeaters" against baseline obligations):

$$\text{HigherConflicting}(r, jur) \equiv { r' \in jur.\text{rules} \mid \text{HasPrecedenceOver}(r', r, jur, jur) = \text{true} \land \text{Conflicts}(r', r) = \text{true} }$$

```text
 ∀ r' ∈ HigherConflicting(r, jur),
 ⟨jur, σ⟩ ⊢ ElementsSatisfied(r') ⇓ v_sat(r')
 ⟨jur, σ⟩ ⊢ IsDefeated(r') ⇓ v_def(r')
──────────────────────────────────────────────────────────────────────────────── (Eval-IsDefeated)
 ⟨jur, σ⟩ ⊢ IsDefeated(r) ⇓ ⋁^K { and_K(v_sat(r'), not_M3(v_def(r'))) }
```

---

### 5.3. The Eight Hohfeldian Relations

For a successful evaluation define $\pi_+(x)=(x=\mathbf T)$ and
$\pi_-(x)=(x=\mathbf F)$, both Boolean. Thus $\pi_+(\mathbf U)=\pi_-(\mathbf U)=\text{false}$.
The equations below describe successful values; errors are distinct from
either truth value. Correlatives remain equal, but opposites are not exhaustive
Boolean complements when normative inference abstains.

```text
 FIRST-ORDER (CONDUCT) SECOND-ORDER (COMPETENCE)

 Duty ◄─────────────► Claim Power ◄─────────────► Liability
 ▲ ▲ ▲ ▲ ▲ ▲ ▲ ▲
 │ │ Jural │ │ │ │ Jural │ │
 │ │ Opposites │ │ │ │ Opposites │ │
 ▼ ▼ ▼ ▼ ▼ ▼ ▼ ▼
 Privilege ◄───────────► NoRight Immunity ◄───────────► Disability
```

#### First-Order Conduct Relations:
* **Duty**: An affirmative or negative obligation binding an obligor towards an obligee:
 $$\text{Duty}(\alpha, \text{obligor}, \text{obligee}, jur) \equiv \pi_+(\mathcal D(\alpha, \text{obligor}, \text{obligee}, jur))$$
* **Claim**: The jural correlative of Duty. An entitlement held by an obligee against an obligor:
 $$\text{Claim}(\alpha, \text{obligee}, \text{obligor}, jur) \equiv \text{Duty}(\alpha, \text{obligor}, \text{obligee}, jur)$$
* **Privilege (Liberty)**: The jural opposite of Duty. The legal freedom to perform conduct without counterparty right to judicial enforcement:
 $$\text{Privilege}(\alpha, \text{obligor}, \text{obligee}, jur) \equiv \pi_-(\mathcal D(\text{negate}(\alpha), \text{obligor}, \text{obligee}, jur))$$
* **NoRight**: The jural correlative of Privilege and opposite of Claim:
 $$\text{NoRight}(\alpha, \text{obligee}, \text{obligor}, jur) \equiv \text{Privilege}(\alpha, \text{obligor}, \text{obligee}, jur)$$

#### Second-Order Competence Relations:
* **Power**: Legal competence authorizing an obligor to alter the legal entitlements of an obligee:
 $$\text{Power}(\alpha, \text{obligor}, \text{obligee}, jur) \equiv \pi_+(\mathcal P(\alpha, \text{obligor}, \text{obligee}, jur))$$
* **Liability**: The jural correlative of Power. The legal vulnerability to having one's status altered:
 $$\text{Liability}(\alpha, \text{obligee}, \text{obligor}, jur) \equiv \text{Power}(\alpha, \text{obligor}, \text{obligee}, jur)$$
* **Immunity**: The jural opposite of Power. Legal exemption from having one's entitlements altered by a counterparty:
 $$\text{Immunity}(\alpha, \text{obligee}, \text{obligor}, jur) \equiv \pi_-(\mathcal P(\alpha, \text{obligor}, \text{obligee}, jur))$$
* **Disability**: The jural correlative of Immunity. The total absence of legal competence:
 $$\text{Disability}(\alpha, \text{obligor}, \text{obligee}, jur) \equiv \text{Immunity}(\alpha, \text{obligee}, \text{obligor}, jur)$$

---

## 6. Formal Foundation & Jurisprudential Theorems

The following theorem groups state the jurisprudential properties of the
binary public interface. Write
$x\wedge_R y$ and $x\vee_R y$ for conjunction and disjunction lifted to
$\operatorname{Result}(\text{Bool})$: when both evaluations succeed, combine
their Boolean values; otherwise preserve the evaluation error. Consequently,
an error is never mistaken for an absent legal position.

The opposite relations are mutually exclusive when established, but they are
not exhaustive Boolean complements: normative silence can make both
opposites false. The counterexamples below distinguish this jurisprudential
neutrality from a presumption of liberty or immunity.

**Foundation qualification:** The Lean axiom report for the exported
`action_not_self_dual`, `theorem_ross_shield_duty`, and
`claim_privilege_incompatibility` includes Lean's standard `propext`,
`Classical.choice`, and `Quot.sound`. The formal theorems therefore do not have
an empty Lean axiom dependency list.

### 6.1. The Fundamental Action Duality Metatheorem

#### `action_not_self_dual`
$$\text{Theorem action\_not\_self\_dual}: \forall \alpha \in \text{Action}, \neg (\alpha \equiv_\Sigma \text{negate}(\alpha))$$
* **Jurisprudential Rationale (Why)**: An action and its refraining prohibition are mutually exclusive in legal philosophy. If performing an act were semantically identical to refraining from it, the deontic distinction between compliance and violation would collapse into absurdity.
* **Proof Mechanics (How)**: Grounded in the algebraic structure of the action term algebra $\Sigma / \equiv_\Sigma$. Structural induction proves that contradictory conduct terms map to disjoint equivalence classes under involution, subject to the Lean foundation qualification above.

---

### 6.2. Theorem Group 0: Core Algebraic, Action & Preemption Lemmas

#### `dual_involution`
$$\text{Theorem dual\_involution}: \forall \alpha \in \text{Action}, \text{negate}(\text{negate}(\alpha)) = \alpha$$
* **Jurisprudential Rationale (Why)**: Double negation elimination in conduct. Refraining from refraining is identical to affirmative performance.
* **Proof Mechanics (How)**: Proven by structural induction on the constructors of `Action`.

#### Three-valued negation is involutive
$$\forall x \in \mathcal{M}_3, \text{not\_M3}(\text{not\_M3}(x)) = x$$
* **Jurisprudential Rationale (Why)**: Negation of legal status in McCarthy's definedness lattice is strictly involutive ($\mathbf{T} \mapsto \mathbf{F}, \mathbf{F} \mapsto \mathbf{T}, \mathbf{U} \mapsto \mathbf{U}$).
* **Proof Mechanics (How)**: Proven by exhaustive case analysis over the finite domain ${\mathbf{T}, \mathbf{F}, \mathbf{U}}$.

#### `action_dual_neq`
$$\text{Theorem action\_dual\_neq}: \forall \alpha \in \text{Action}, \alpha \neq \text{negate}(\alpha)$$
* **Jurisprudential Rationale (Why)**: An action term can never be syntactically identical to its dual.
* **Proof Mechanics (How)**: Proven by case analysis on constructor disjointness of `Action`.

#### `action_not_self_dual_bool`
$$\text{Theorem action\_not\_self\_dual\_bool}: \forall \alpha \in \text{Action}, (\alpha \equiv_\Sigma \text{negate}(\alpha)) = \text{false}$$
* **Jurisprudential Rationale (Why)**: Provides a computable boolean decision procedure witnessing action non-self-duality.
* **Proof Mechanics (How)**: Proven by boolean reflection of the `action_not_self_dual` metatheorem.

#### `priority_asymmetry` & `precedence_asymmetry`
$$\text{Theorem priority\_asymmetry}: \forall p_1 p_2 \in \text{Priority}, (\text{Priority.gt}(p_1, p_2) = \text{true} \land \text{Priority.gt}(p_2, p_1) = \text{true}) \leftrightarrow \text{False}$$
$$\text{Theorem precedence\_asymmetry}: \forall r_1 r_2 \in \text{Rule}, \forall j_1 j_2 \in \text{Jurisdiction}, (\text{HasPrecedenceOver}(r_1, r_2, j_1, j_2) = \text{true} \land \text{HasPrecedenceOver}(r_2, r_1, j_2, j_1) = \text{true}) \leftrightarrow \text{False}$$
* **Jurisprudential Rationale (Why)**: Precedence is asymmetric across and within jurisdictions. Two legal rules cannot simultaneously preempt each other.
* **Proof Mechanics (How)**: Unfolded definitions of strict linear order on discrete priorities and the irreflexivity of lexicographical preemption.

#### `semanticActionEq` Equivalence Properties
$$\text{Theorem semanticActionEq\_refl}: \forall \alpha \in \text{Action}, (\alpha \equiv_\Sigma \alpha) = \text{true}$$
$$\text{Theorem semanticActionEq\_symm}: \forall \alpha \beta \in \text{Action}, (\alpha \equiv_\Sigma \beta) = \text{true} \implies (\beta \equiv_\Sigma \alpha) = \text{true}$$
$$\text{Theorem semanticActionEq\_trans}: \forall \alpha \beta \gamma \in \text{Action}, (\alpha \equiv_\Sigma \beta) = \text{true} \land (\beta \equiv_\Sigma \gamma) = \text{true} \implies (\alpha \equiv_\Sigma \gamma) = \text{true}$$
* **Jurisprudential Rationale (Why)**: Proves that semantic action equivalence modulo the equational theory is a decidable equivalence relation.
* **Proof Mechanics (How)**: Reflexivity, symmetry, and transitivity of the quotient congruence relation over canonical equational normal forms.

---

### 6.3. Theorem Group 1: Conjunction Product Homomorphisms

#### `theorem_duty_conjunction_product`
$$\text{Theorem theorem\_duty\_conjunction\_product}: \forall X Y \in \text{Action}, \forall A B \in \text{Agent}, \forall jur \in \text{Jurisdiction},$$
$$\text{Duty}(\text{joint}(X, Y), A, B, jur) = \text{Duty}(X, A, B, jur)\wedge_R\text{Duty}(Y, A, B, jur)$$
* **Jurisprudential Rationale (Why)**: An obligation to perform concurrent conduct $X \otimes Y$ holds if and only if both $X$ and $Y$ are individually obligatory.
* **Proof Mechanics (How)**: The three-valued conjunction is projected to Boolean conjunction, with errors preserved.

#### `theorem_power_conjunction_product`
$$\text{Theorem theorem\_power\_conjunction\_product}: \forall X Y \in \text{Action}, \forall A B \in \text{Agent}, \forall jur \in \text{Jurisdiction},$$
$$\text{Power}(\text{joint}(X, Y), A, B, jur) = \text{Power}(X, A, B, jur)\wedge_R\text{Power}(Y, A, B, jur)$$
* **Jurisprudential Rationale (Why)**: Legal competence to execute a joint institutional transformation $X \otimes Y$ requires concurrent competence over both constituent acts.
* **Proof Mechanics (How)**: The three-valued conjunction is projected to Boolean conjunction, with errors preserved.

---

### 6.4. Theorem Group 2: Complete Hohfeldian Structural Identities

#### `hohfeld_claim_duty_correlative`
$$\text{Theorem hohfeld\_claim\_duty\_correlative}: \forall \alpha \in \text{Action}, \forall B A \in \text{Agent}, \forall jur \in \text{Jurisdiction}, \text{Claim}(\alpha, B, A, jur) = \text{Duty}(\alpha, A, B, jur)$$
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's first-order correlative: $B$ holds a Claim against $A$ if and only if $A$ owes a Duty to $B$.
* **Proof Mechanics (How)**: Definitional equality.

#### `hohfeld_privilege_duty_opposite`
$$\text{Privilege}(\alpha,A,B,jur)=\operatorname{ok}(\text{true})\ \implies\ \text{Duty}(\text{negate}(\alpha),A,B,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: An established privilege to perform excludes an established duty to refrain. The converse does not follow from silence alone.
* **Proof Mechanics (How)**: The affirmative denial of a normative consequence excludes its affirmation.

#### `hohfeld_noright_privilege_correlative` & `hohfeld_noright_claim_opposite`
$$\text{Theorem hohfeld\_noright\_privilege\_correlative}: \forall \alpha \in \text{Action}, \forall B A \in \text{Agent}, \forall jur \in \text{Jurisdiction}, \text{NoRight}(\alpha, B, A, jur) = \text{Privilege}(\alpha, A, B, jur)$$
$$\text{Theorem hohfeld\_noright\_claim\_opposite}: \text{NoRight}(\alpha,B,A,jur)=\operatorname{ok}(\text{true})\ \implies\ \text{Claim}(\text{negate}(\alpha),B,A,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: $B$ having No-Right against $A$ is the correlative of $A$'s Privilege, and the opposite of $B$ holding a Claim over $A$'s refraining.
* **Proof Mechanics (How)**: Correlativity is definitional; opposition follows from incompatibility of affirmation and denial.

#### `hohfeld_liability_power_correlative`
$$\text{Theorem hohfeld\_liability\_power\_correlative}: \forall \alpha \in \text{Action}, \forall B A \in \text{Agent}, \forall jur \in \text{Jurisdiction}, \text{Liability}(\alpha, B, A, jur) = \text{Power}(\alpha, A, B, jur)$$
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's second-order correlative: $B$ is under a Liability to $A$'s institutional act if and only if $A$ holds the legal Power.
* **Proof Mechanics (How)**: Definitional equality.

#### `hohfeld_immunity_power_opposite` & `hohfeld_disability_immunity_correlative` & `hohfeld_disability_liability_opposite`
$$\text{Theorem hohfeld\_immunity\_power\_opposite}: \text{Immunity}(\alpha,B,A,jur)=\operatorname{ok}(\text{true})\ \implies\ \text{Power}(\alpha,A,B,jur)=\operatorname{ok}(\text{false})$$
$$\text{Theorem hohfeld\_disability\_immunity\_correlative}: \forall \alpha \in \text{Action}, \forall A B \in \text{Agent}, \forall jur \in \text{Jurisdiction}, \text{Disability}(\alpha, A, B, jur) = \text{Immunity}(\alpha, B, A, jur)$$
$$\text{Theorem hohfeld\_disability\_liability\_opposite}: \text{Disability}(\alpha,A,B,jur)=\operatorname{ok}(\text{true})\ \implies\ \text{Liability}(\alpha,B,A,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: An established immunity excludes counterparty power; disability is its correlative and excludes liability. Silence alone does not establish immunity.
* **Proof Mechanics (How)**: Correlativity is definitional; opposition follows from incompatibility of affirmation and denial.

#### `privilege_to_refrain_excludes_duty` & `immunity_excludes_power`
$$\text{Theorem privilege\_to\_refrain\_excludes\_duty}: \text{Privilege}(\text{negate}(\alpha),A,B,jur)=\operatorname{ok}(\text{true})\ \implies\ \text{Duty}(\alpha,A,B,jur)=\operatorname{ok}(\text{false})$$
$$\text{Theorem immunity\_excludes\_power}: \text{Immunity}(\alpha,B,A,jur)=\operatorname{ok}(\text{true})\ \implies\ \text{Power}(\alpha,A,B,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: Established opposites exclude affirmative duties or powers. They cannot be recovered as Boolean complements from an absent relation alone.
* **Proof Mechanics (How)**: Apply the opposition results and action dual involution.
* **Neutrality counterexamples**: `duty_absence_does_not_imply_privilege` and `power_absence_does_not_imply_immunity` construct empty snapshots in which both an affirmation and its opposite are false.

The conclusions establish that the duty or power is **false**, not that it is
true. For a successfully evaluated duty and the corresponding privilege to
perform its dual:

| Normative determination concerning $D(\alpha)$ | `Duty(α)` | `Privilege(negate(α))` |
| :--- | :---: | :---: |
| An effective rule affirms the duty | true | false |
| An effective rule denies the duty | false | true |
| No effective rule determines the duty | false | false |

The final row shows why absence of a duty is not equivalent to an established
privilege. Equating them would introduce a default liberty; the calculus
instead leaves such defaults to user-authored rules. The same distinction
applies to power and immunity.

---

### 6.5. Theorem Group 3: Axiom D Soundness & Jural Incompatibility

#### `theorem_axiom_d_duty`
$$\text{Theorem theorem\_axiom\_d\_duty}: \forall jur \in \text{Jurisdiction}, \vdash jur \ \mathbf{consistent} \implies \forall \alpha \in \text{Action}, \forall A B \in \text{Agent},$$
$$\neg(\text{Duty}(\alpha,A,B,jur)=\operatorname{ok}(\text{true})\land\text{Duty}(\text{negate}(\alpha),A,B,jur)=\operatorname{ok}(\text{true}))$$
* **Jurisprudential Rationale (Why)**: Proves that in a consistent jurisdiction, simultaneous affirmative duty and duty to refrain is impossible (Axiom D: $\neg(\mathcal{O}(\alpha) \land \mathcal{O}(\text{negate}(\alpha)))$).
* **Proof Mechanics (How)**: Directly instantiates the deontic consistency clause of `ConsistentJurisdiction`.

#### `theorem_axiom_d_power`
$$\text{Theorem theorem\_axiom\_d\_power}: \forall jur \in \text{Jurisdiction}, \vdash jur \ \mathbf{consistent} \implies \forall \alpha \in \text{Action}, \forall A B \in \text{Agent},$$
$$\neg(\text{Power}(\alpha,A,B,jur)=\operatorname{ok}(\text{true})\land\text{Power}(\alpha,A,B,jur)=\operatorname{ok}(\text{false}))$$
* **Jurisprudential Rationale (Why)**: A successful power query cannot simultaneously report an established power ($\operatorname{ok}(\text{true})$) and an unestablished power ($\operatorname{ok}(\text{false})$).
* **Proof Mechanics (How)**: A single successful Boolean result cannot equal both `true` and `false`; the consistency assumption is not needed for this observation.

#### `claim_privilege_incompatibility` & `power_disability_incompatibility`
$$\text{Theorem claim\_privilege\_incompatibility}: \neg (\text{Claim}(\alpha,B,A,jur)=\operatorname{ok}(\text{true})\land\text{Privilege}(\text{negate}(\alpha),A,B,jur)=\operatorname{ok}(\text{true}))$$
$$\text{Theorem power\_disability\_incompatibility}: \neg (\text{Power}(\alpha,A,B,jur)=\operatorname{ok}(\text{true})\land\text{Disability}(\alpha,A,B,jur)=\operatorname{ok}(\text{true}))$$
* **Jurisprudential Rationale (Why)**: Proves that an active claim excludes a counterparty's privilege to do the dual action, and an active power excludes a counterparty disability.
* **Proof Mechanics (How)**: Unfolds definitions, rewrites involutions, and derives a contradiction from the impossibility of $\mathbf{T} = \mathbf{F}$.

---

### 6.6. Theorem Group 4: Conflict Scoping, Modality Isolation & Non-Self-Defeat

#### `isolation_modality`
$$\text{Theorem isolation\_modality}: \forall r_1 r_2 \in \text{Rule}, r_1.\text{modality} \neq r_2.\text{modality} \implies \text{Conflicts}(r_1, r_2) = \text{false}$$
* **Jurisprudential Rationale (Why)**: First-order conduct duties and second-order institutional powers belong to disjoint normative categories; they can never conflict.
* **Proof Mechanics (How)**: Evaluates `Conflicts`, rewrites the modality equality check to `false`, and simplifies.

#### `isolation_action` (Forrester Shield)
$$\text{Theorem isolation\_action}: \forall r_1 r_2 \in \text{Rule}, \neg (r_1.\text{action} \equiv_\Sigma r_2.\text{action}) \land \neg (r_1.\text{action} \equiv_\Sigma \text{negate}(r_2.\text{action})) \implies \text{Conflicts}(r_1, r_2) = \text{false}$$
* **Jurisprudential Rationale (Why)**: Rules commanding distinct non-dual actions never defeat each other. Solves the Forrester "Gentle Murder" paradox: an obligation to do a remedial act does not defeat or conflict with the prohibition of the primary act.
* **Proof Mechanics (How)**: Unfolds `Conflicts`, proves the action equivalence checks evaluate to `false`, and simplifies.

#### `non_self_defeat`
$$\text{Theorem non\_self\_defeat}: \forall r \in \text{Rule}, \text{Conflicts}(r, r) = \text{false}$$
* **Jurisprudential Rationale (Why)**: No legal rule can conflict with or defeat itself.
* **Proof Mechanics (How)**: Unfolds `Conflicts` and rewrites using the action non-self-duality theorem via `action_not_self_dual_bool`.

---

### 6.7. Theorem Group 5: Deontic Paradox Dissolution (Ross & Competence Shields)

#### `theorem_ross_shield_duty`
$$\text{Theorem theorem\_ross\_shield\_duty}: \exists X,Y,A,B,jur,\ \text{Duty}(X,A,B,jur)=\operatorname{ok}(\text{true}) \ \land\ \text{Duty}(\text{elective}(X,Y),A,B,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: Dissolves Ross's Paradox (*"If you ought to mail a letter, you ought to mail or burn it"*). In H-KM3, alternative conduct $X \oplus Y$ is an algebraic term in $\Sigma$, not a logical disjunction of norms. Having a duty to do $X$ does not entail a duty over $X \oplus Y$.
* **Proof Mechanics (How)**: Constructively witnesses a model jurisdiction containing an obligation for $X$, demonstrating that $X$ has an established duty while the elective action does not.

#### `theorem_ross_shield_power`
$$\text{Theorem theorem\_ross\_shield\_power}: \exists X,Y,A,B,jur,\ \text{Power}(X,A,B,jur)=\operatorname{ok}(\text{true}) \ \land\ \text{Power}(\text{elective}(X,Y),A,B,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: The Competence Shield. Legal power to exercise an elective portfolio does not reduce to the disjunction of powers over individual atomic acts.
* **Proof Mechanics (How)**: Constructively witnesses a model jurisdiction with power over $X$, demonstrating divergence between the elective action query and disjunctive evaluation.

---

### 6.8. Theorem Group 6: Compositional Jural Distributions over Action Algebra

#### `claim_joint_distribution` & `privilege_elective_distribution`
$$\text{Theorem claim\_joint\_distribution}: \text{Claim}(\text{joint}(X,Y),B,A,jur)=\text{Claim}(X,B,A,jur)\wedge_R\text{Claim}(Y,B,A,jur)$$
$$\text{Theorem privilege\_elective\_distribution}: \text{Privilege}(\text{elective}(X,Y),A,B,jur)=\text{Privilege}(X,A,B,jur)\vee_R\text{Privilege}(Y,A,B,jur)$$
* **Jurisprudential Rationale (Why)**: Claims over concurrent conduct distribute homomorphically. An established privilege over an elective action corresponds to an established privilege for at least one constituent; silence by itself establishes neither.
* **Proof Mechanics (How)**: Apply action De Morgan duality and the three-valued conjunction and denial projections, preserving errors.

#### `noright_joint_distribution`
$$\text{NoRight}(\text{joint}(X,Y),B,A,jur)=\text{NoRight}(\text{negate}(\text{elective}(\text{negate}(X),\text{negate}(Y))),B,A,jur)$$
* **Jurisprudential Rationale (Why)**: The no-right concerning joint conduct is unchanged when the conduct is expressed through its De Morgan dual.
* **Proof Mechanics (How)**: Action duality and involution; no unwarranted Boolean-complement assumption is required.

#### `privilege_joint_non_distributivity`
$$\text{Theorem privilege\_joint\_non\_distributivity}: \exists X,Y,A,B,jur,\ \text{Privilege}(\text{joint}(X,Y),A,B,jur)=\operatorname{ok}(\text{true}) \ \land\ \text{Privilege}(X,A,B,jur)=\operatorname{ok}(\text{false}) \ \land\ \text{Privilege}(Y,A,B,jur)=\operatorname{ok}(\text{false})$$
* **Jurisprudential Rationale (Why)**: A privilege for joint conduct is a distinct legal position and need not be the conjunction of separately established privileges for its components.
* **Proof Mechanics (How)**: Constructive counter-model with an express denial of the duty to refrain from the joint action and no separately established component privileges.

#### `immunity_elective_non_distributivity`
$$\text{Theorem immunity\_elective\_non\_distributivity}: \exists X,Y,A,B,jur,\ \text{Immunity}(\text{elective}(X,Y),B,A,jur)=\operatorname{ok}(\text{true})\ \land\ \text{Power}(X,A,B,jur)=\operatorname{ok}(\text{true})\ \land\ \text{Power}(Y,A,B,jur)=\operatorname{ok}(\text{true})$$
* **Jurisprudential Rationale (Why)**: Immunity against an elective institutional transformation cannot be decomposed into a simple conjunction of atomic powers.
* **Proof Mechanics (How)**: Constructive counter-model verifying non-distributivity over elective transitions.

---

### 6.9. Theorem Group 7: Institutional Nullity & Operational Termination

#### `hartian_institutional_nullity`
$$\text{Theorem hartian\_institutional\_nullity}: \forall {\sigma : \text{Type}}, \forall \Delta : \text{Action} \times \text{Agent} \times \text{Agent} \times \text{Jurisdiction} \times \sigma \to \sigma,$$
$$(\forall \alpha \text{ obl oblg } jur \ st, \text{Power}(\alpha, \text{obl}, \text{oblg}, jur) = \operatorname{ok}(\text{false}) \implies \Delta(\alpha, \text{obl}, \text{oblg}, jur, st) = st) \implies$$
$$\forall \alpha A B jur st, \text{Power}(\alpha, A, B, jur) = \operatorname{ok}(\text{false}) \implies \Delta(\alpha, A, B, jur, st) = st$$
* **Jurisprudential Rationale (Why)**: Formalizes H.L.A. Hart's doctrine of *Institutional Nullity* under an explicit transition guard. A successful determination of absent power produces an identity transformation; an evaluation error is not treated as absence of power.
* **Proof Mechanics (How)**: Direct application of the institutional state transition guard hypothesis.

#### `duty_eval_terminates` & `power_eval_terminates`
$$\text{Theorem duty\_eval\_terminates}: \forall \alpha,A,B,jur,\ \exists \text{result}\in\operatorname{Result}(\text{Bool}),\ \text{Duty}(\alpha,A,B,jur)=\text{result}$$
$$\text{Theorem power\_eval\_terminates}: \forall \alpha,A,B,jur,\ \exists \text{result}\in\operatorname{Result}(\text{Bool}),\ \text{Power}(\alpha,A,B,jur)=\text{result}$$
* **Jurisprudential Rationale (Why)**: Every query returns either a binary position or a separate evaluation error.
* **Proof Mechanics (How)**: Each statement chooses the corresponding query result as its witness. It does not prove that every jurisdiction yields a successful result.

---

### 6.10. Theorem Group 8: Structural Well-Formedness Corollaries

#### `preemption_decidability` (Corollary 1)
$$\text{Theorem preemption\_decidability}: \forall jur \in \text{Jurisdiction}, \vdash jur \ \mathbf{wf} \implies \forall r_1 r_2 \in jur.\text{rules}, (r_1 \neq r_2 \land \text{Conflicts}(r_1, r_2) = \text{true}) \implies (\text{HasPrecedenceOver}(r_1, r_2, jur, jur) = \text{true} \mathbin{\underline{\lor}} \text{HasPrecedenceOver}(r_2, r_1, jur, jur) = \text{true})$$
* **Jurisprudential Rationale (Why)**: Antinomic ties between conflicting rules are impossible in well-formed legal orders.

#### `no_direct_dependency_cycle` (Corollary 2)
$$\text{Theorem no\_direct\_dependency\_cycle}: \forall jur \in \text{Jurisdiction}, \vdash jur \ \mathbf{wf} \implies \forall r \in jur.\text{rules}, \neg \text{RuleDependsOn}(jur)(r, r)$$
* **Jurisprudential Rationale (Why)**: Direct self-referential circularity (a rule conditioning on its own detached consequence) is impossible.
* **Proof Mechanics (How)**: Follows immediately from the base case of the `AcyclicNormativeDependencies` invariant clause.

#### `no_mutual_dependency_cycle` (Corollary 3) & `defeat_prerequisite_loop_impossible` (Corollary 4)
$$\text{Theorem no\_mutual\_dependency\_cycle}: \forall jur \in \text{Jurisdiction}, \vdash jur \ \mathbf{wf} \implies \forall r_1 r_2 \in jur.\text{rules}, \text{RuleDependsOn}(jur)(r_1, r_2) \land \text{RuleDependsOn}(jur)(r_2, r_1) \implies \text{False}$$
$$\text{Theorem defeat\_prerequisite\_loop\_impossible}: \forall jur \in \text{Jurisdiction}, \vdash jur \ \mathbf{wf} \implies \forall r_1 r_2 \in jur.\text{rules}, (\text{RuleDependsOn\_Defeat}(r_1, r_2) \land \text{RuleDependsOn\_Prereq}(r_2, r_1)) \implies \text{False}$$
* **Jurisprudential Rationale (Why)**: No two rules can cross-depend on each other, and a defeater rule cannot depend upon the very subordinate rule it defeats.
* **Proof Mechanics (How)**: Chains dependencies via transitivity of transitive closure to construct a 2-cycle, which directly violates the `AcyclicNormativeDependencies` invariant.

---

### 6.11. Theorem Group 9: Truth Tables & Classical Preemption

#### `lex_superior_preemption` & `lex_specialis_preemption`
$$\text{Theorem lex\_superior\_preemption}: \forall r_1 r_2 \in \text{Rule}, \forall j_1 j_2 \in \text{Jurisdiction}, \text{Priority.gt}(j_1.\text{priority}, j_2.\text{priority}) = \text{true} \implies \text{HasPrecedenceOver}(r_1, r_2, j_1, j_2) = \text{true}$$
$$\text{Theorem lex\_specialis\_preemption}: \forall r_1 r_2 \in \text{Rule}, \forall jur \in \text{Jurisdiction}, \text{Priority.gt}(r_1.\text{priority}, r_2.\text{priority}) = \text{true} \implies \text{HasPrecedenceOver}(r_1, r_2, jur, jur) = \text{true}$$
* **Jurisprudential Rationale (Why)**: Proves that jurisdictional constitutional rank strictly dominates local rule rank (*Lex Superior*), and intra-jurisdictional priority governs within equal jurisdictional rank (*Lex Specialis*).
* **Proof Mechanics (How)**: Case analysis on the hierarchical definition of `HasPrecedenceOver` and the irreflexivity of strict discrete priority ordering.

#### De Morgan's Laws for $\mathcal M_3$
$$\forall p q \in \mathcal{M}_3, \text{not\_M3}(\text{and\_K}(p, q)) = \text{or\_K}(\text{not\_M3}(p), \text{not\_M3}(q))$$
$$\forall p q \in \mathcal{M}_3, \text{not\_M3}(\text{or\_K}(p, q)) = \text{and\_K}(\text{not\_M3}(p), \text{not\_M3}(q))$$
* **Jurisprudential Rationale (Why)**: De Morgan's laws hold symmetrically across Strong Kleene 3-valued truth lattices.
* **Proof Mechanics (How)**: Exhaustive truth table verification over all 9 combinations in $\mathcal{M}_3 \times \mathcal{M}_3$.

---

## 7. Connectives, Defeasibility & Kleene Truth Tables

### 7.1. The Root Primitive: McCarthy Sequential Conditional (`cond`)
$$\text{cond} : \mathcal{M}_3 \times \mathcal{M}_3 \times \mathcal{M}_3 \to \mathcal{M}_3$$
$$\text{cond}(\mathbf{T}, t, \_) \equiv t$$
$$\text{cond}(\mathbf{F}, \_, f) \equiv f$$
$$\text{cond}(\mathbf{U}, \_, \_) \equiv \mathbf{U}$$

#### Jurisprudential Rationale for `cond`:
Contract drafting is fundamentally conditional:
$$\text{cond}(\text{ConditionPrecedent}, \text{ObligationConsequence}, \text{FallbackOrExcused})$$
* If the condition is verified ($\mathbf{T}$), the primary consequence $t$ attaches.
* If the condition fails ($\mathbf{F}$), the fallback or penalty consequence $f$ attaches.
* If the normative condition abstains ($\mathbf{U}$), the abstract conditional abstains ($\mathbf{U}$). This is not an unknown empirical observation: every action observation at the snapshot is binary.

This shields contracts from the paradoxes of material implication. Standard contractual conditions precedent without explicit fallback clauses are instantiated as $\text{cond}(\text{Condition}, \text{Consequence}, \mathbf{U})$.

### 7.2. Circumscriptive Rule Defeat & The Principle of Revival (`IsDefeated`)
A rule $r$ is defeated in jurisdiction $jur$ if and only if there exists a higher-precedence conflicting rule $r'$ that is *itself effectively active* (both prerequisite-satisfied and undefeated). This mechanizes the classical jurisprudential **Principle of Revival / Repristination**:

$$\text{IsDefeated}(r : \text{Rule}, jur : \text{Jurisdiction}) : \mathcal{M}_3 \equiv \bigvee^K { \text{EffectiveCondition}(r', jur) \mid r' \in jur.\text{rules}, \text{HasPrecedenceOver}(r', r, jur, jur) = \text{true} \land \text{Conflicts}(r', r) = \text{true} }$$
$$\text{EffectiveCondition}(r : \text{Rule}, jur : \text{Jurisdiction}) : \mathcal{M}_3 \equiv \text{and\_K}(\text{ElementsSatisfied}(r, jur), \text{not\_M3}(\text{IsDefeated}(r, jur)))$$

### 7.3. Complete Connective Truth Table

| $p$ | $q$ | $\text{not\_M3}(p)$ | $\text{and\_K}(p, q)$ | $\text{or\_K}(p, q)$ | $\text{cond}(p, q, \mathbf{U})$ |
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

## 8. Theoretical Computational Complexity: $O(N^2)$ Bound

Under the cost and shared-evaluation assumptions below, both **Static Well-Formedness Validation** and **Dynamic Normative Detachment** admit a theoretical **$O(N^2)$** strategy, where $N$ is the number of rules in a jurisdiction. This is not a formal complexity theorem about every evaluation procedure.

### 8.1. Parameterization and Cost Model
* $N = |jur.\text{rules}|$: Total rules in $jur$.
* $K = \max_{r \in jur.\text{rules}} |r.\text{elements}|$: Maximum elements per rule checklist. Bounded drafting constant: $K = O(1)$.
* **Action Costs**: Action sizes and semantic equivalence checks ($\alpha \equiv_\Sigma \beta$) are bounded independently of $N$.
* **Observation Costs**: Each call to $\operatorname{observe}(\alpha)$ is bounded independently of $N$.
* **Shared Evaluation**: The dependency graph covers all constituent normative queries, and intermediate results are shared.

### 8.2. Static Validation Complexity: $O(N^2)$
1. **Invariant 1 (Local Priority Injectivity)**: Pairwise priority checks across $N$ rules execute in **$O(N^2)$**.
2. **Invariant 2 (Conflict Decidability)**: Evaluating $\text{Conflicts}(r_1, r_2)$ across all unordered rule pairs inspects $N(N - 1)/2$ pairs in **$O(N^2)$**.
3. **Invariant 3 (Acyclicity of $G^*$)**:
  * Prerequisite Edges: $|E_{\text{prereq}}| \le N^2 = O(N^2)$; a single prerequisite may match multiple rules.
  * Defeat Edges: $|E_{\text{defeat}}| \le N^2 = O(N^2)$.
 * Total Graph Size: $|V| = N$, $|E| \le O(N^2)$.
 * Cycle Detection (Tarjan or Kahn): $O(|V| + |E|) =$ **$O(N^2)$**.

Sum of static checks: $O(N^2) + O(N^2) + O(N^2) =$ **$O(N^2)$**.

### 8.3. Dynamic Detachment Complexity: $O(N^2)$
Because Invariant 3 guarantees that $G^*$ is a Directed Acyclic Graph (DAG), execution admits an optimal dynamic programming schedule along a reverse topological ordering $\pi$:
1. **Topological Sort**: Computable in $O(|V| + |E|) = O(N^2)$.
2. **Bottom-Up Element Evaluation**: Visiting rules along $\pi$, evaluating $\text{ElementsSatisfied}(r)$ reads precomputed prerequisite values in $O(1)$. Across all $N$ rules: $N \cdot O(K) =$ **$O(N)$**.
3. **Bottom-Up Defeat Evaluation**: Evaluating $\text{IsDefeated}(r)$ inspects incoming defeat edges. Across the entire traversal:
 $$\sum_{r \in V} \text{deg}_{\text{in}}^{\text{defeat}}(r) = |E_{\text{defeat}}| \le O(N^2)$$
4. **Priority Supremum**: Scanning applicable active rules via argmax runs in **$O(N)$**.

Total dynamic detachment under memoization: $O(N^2) + O(N) + O(N^2) + O(N) =$ **$O(N^2)$**.

---

## 9. Consolidated Summary Table: Stratified Jurisprudence to Formal Logic

| Legal Concept | H-KM3 Formal Notation | Mathematical Status & Formal Semantics |
| :--- | :--- | :--- |
| **Non-Self-Duality** | $\neg (\alpha \equiv_\Sigma \text{negate}(\alpha))$ | **Proven Metatheorem**: Intrinsic algebraic property of conduct terms under jural involution; see §6 for Lean's axiom dependencies. |
| **Truth Lattice (M3)** | ${\mathbf{T}, \mathbf{F}, \mathbf{U}}$ | Defeasible inference: affirmation, denial, and abstention. Inputs and final legal positions are binary. |
| **Agential Sort** | `Agent` | Open foundational sort of discrete legal persons with decidable identity. |
| **Agential Attribution**| `OptionAgent ::= None \| Some(A)` | Nullable attribution distinguishing impersonal events / acts of God (`None`) from deliberate conduct (`Some(A)`). |
| **Discrete Priority** | $\text{Priority} \equiv \mathbb{Z} \cup {+\infty, -\infty}$ | Extended discrete integer ranks supporting boundary bounds ${+\infty, -\infty}$. |
| **Preemption Order** | $\text{HasPrecedenceOver}(r_1, r_2, j_1, j_2)$ | Strict binary preemption relation: Lex Superior dominating Lex Specialis across or within jurisdictions. |
| **The Normative Order** | $\text{Jurisdiction} \equiv \langle \text{id}, \text{priority}, \text{rules}, \text{observe} \rangle$ | An immutable normative snapshot pairing a priority rank, rule set, and binary observation function. |
| **Prerequisite Elements**| `Element` | Inductive prerequisite terms querying empirical conduct occurrences (`RequireAction`), powers (`RequirePower`), or duties (`RequireDuty`). |
| **Unified Rule Structure**| $\text{Rule} \equiv \langle \text{id}, \text{prio}, \text{elems}, \text{modality}, \text{action}, \text{obl}, \text{oblg}, \text{csq} \rangle$ | Cartesian record attaching a Hohfeldian modality between parties for an action. |
| **Jural Modality** | $\text{Modality} ::= \text{Duty} \mid \text{Power}$ | Foundational sort distinguishing first-order conduct from second-order competence. |
| **Active Duty** | $\text{Duty}(\alpha, A, B, jur) = \operatorname{ok}(\text{true})$ | Inductively derived query evaluated across active rules and resolved via preemption maximal selection. |
| **Claim-Right** | $\text{Claim}(\alpha, B, A, jur) \equiv \text{Duty}(\dots)$ | Hohfeldian correlative theorem (Definitional equality). |
| **Privilege (Liberty)** | $\text{Privilege}(\alpha, A, B, jur) \equiv \pi_-(\mathcal D(\text{negate}(\alpha), A, B, jur))$ | Established by an effective denial of the duty to refrain; not established by silence alone. |
| **Legal Power** | $\text{Power}(\alpha, A, B, jur) = \operatorname{ok}(\text{true})$ | Derived second-order competence authorizing $A$ to alter $B$'s status via $\alpha$. |
| **Liability** | $\text{Liability}(\alpha, B, A, jur) \equiv \text{Power}(\dots)$ | Hohfeldian correlative theorem of power (Definitional equality). |
| **Immunity Shield** | $\text{Immunity}(\alpha, B, A, jur) \equiv \pi_-(\mathcal P(\alpha, A, B, jur))$ | Established by an effective denial of counterparty power; not established by silence alone. |
| **Disability** | $\text{Disability}(\alpha, A, B, jur) \equiv \text{Immunity}(\dots)$ | Hohfeldian correlative theorem of immunity (Definitional equality). |
| **Duty Product Homomorphism**| $\text{Duty}(\text{joint}(X,Y))=\text{Duty}(X)\wedge_R\text{Duty}(Y)$ | Public theorem: concurrent duty is the error-preserving conjunction of component duties. |
| **Power Product Homomorphism**| $\text{Power}(\text{joint}(X,Y))=\text{Power}(X)\wedge_R\text{Power}(Y)$ | Public theorem: concurrent power is the error-preserving conjunction of component powers. |
| **Action Equivalence** | $\alpha \equiv_\Sigma \beta : \text{Bool}$ | Decidable Boolean check deciding congruence under the ACI equational theory. |
| **Conflict Scoping** | $\text{Conflicts}(r_1, r_2 : \text{Rule}) : \text{Bool}$ | Pairwise boolean filter isolating preemption to identical modalities, parties, and conflicting actions or consequences. |
| **Remedial Independence**| `isolation_action` | Theorem: Secondary remedial sanctions never defeat primary conduct terms (Forrester Shield). |
| **Modality Isolation** | `isolation_modality` | Theorem: Primary conduct duties and secondary competence powers never enter mutual conflict. |
| **Non-Self-Defeat** | `non_self_defeat` | Theorem: Proves $\text{Conflicts}(r, r) = \text{false}$ via action non-self-duality. |
| **Circumscriptive Defeat** | $\text{IsDefeated}(r, jur) = \mathbf{T}$ | A defeated rule abstains and loses its defeating efficacy. For a non-joint query, the highest-priority surviving applicable rule determines the consequence; if none survives, the internal detached value is $\mathbf{U}$ and the final relation is false. This enforces the Principle of Revival. |
| **The Ross Shield** | $\text{Duty}(X)=\operatorname{ok}(\text{true})$, $\text{Duty}(X\oplus Y)=\operatorname{ok}(\text{false})$ | Constructive public theorem: an established duty does not automatically extend to an elective action. |
| **Hartian Nullity** | `hartian_institutional_nullity` | Theorem: A transition satisfying the stated guard is the identity when power is absent. |
| **Axiom D Consistency** | $\text{ConsistentJurisdiction}(jur)$ | Substantive assumption: well-formedness together with absence of simultaneous affirmative duties for an action and its dual. |
