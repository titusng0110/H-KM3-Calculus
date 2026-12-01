# The H-KM3 Calculus Relational Type System (Formal Specification)

---

## 1. The Core Ground Types and Ground Signature Registry

Every entity in the H-KM3 universe belongs to one of ten foundational sorts:

* **Agent**: The inductive agential sort representing distinct legal persons:
  `Agent ::= Alice | Bob | Client | Provider | custom(id : String)`.
* **OptionAgent**: The optional agential attribution sort distinguishing delegable conduct from personal covenants (*intuitu personae*):
  `OptionAgent ::= None | Some(agent : Agent)`.
* **M3**: McCarthy's 3-valued definedness truth lattice `{T, F, U}` (the sole truth lattice of the normative system):
  * `T` = Verified / Compliant / Active
  * `F` = Breached / Falsified / Extinguished / Revoked
  * `U` = Dormant / Undefined / Inapplicable Condition Precedent / Excused (Suppressed)
* **Modality**: The fundamental Hohfeldian relational sort:
  `Modality ::= Duty | Power`.
* **Priority**: The discrete extended integer priority rank sort:
  `Priority ::= negInf | fin(val : ℤ) | posInf` (representing `ℤ ∪ {+∞, -∞}`).
* **Action**: Primitive and composite conduct terms belonging to the inductive term algebra `Σ`. Both physical conduct and institutional legal acts are terms in `Σ`.
* **Element**: The inductive prerequisite sort querying empirical boundary signals in `M3`, derived institutional competence powers, or derived first-order duties.
* **Rule**: A strictly first-order Cartesian record pairing a unique identifier, an intra-jurisdiction priority, a list of prerequisite elements, a jural modality, an action term, a directed agential pair (`obligor`, `obligee`), and a normative consequence.
* **Jurisdiction**: An autonomous, immutable formal normative order pairing a unique system identifier, a base jurisdiction priority rank, and an active rule list.
* **Bool**: The standard meta-theoretic binary sort `{true, false}` governing syntactic identity, decidable relations, and rule conflict detection (`Conflicts`).

> **Architectural Note on Stratification & Execution Guarantees:**
> Priority comparisons are governed by a well-founded lexicographic preemption order: jurisdiction rank strictly dominates local rule rank, yielding an unambiguous total ordering over conflicting rules (*Lex Superior* and *Lex Specialis*). Furthermore, normative dependencies between institutional rules are strictly acyclic across both prerequisites and defeat chains. These foundational guarantees ensure that recursive detachment terminates deterministically without circularity, infinite loops, or arbitrary operational fuel bounds.

---

### The Ground Function Signature Registry

#### Priority Ordering & Rule Projections
* `RulesOf : (jur : Jurisdiction) → List(Rule)`
* `JurisdictionPriorityOf : (jur : Jurisdiction) → Priority`
* `HasPrecedenceOver : (r₁ : Rule, r₂ : Rule, jur : Jurisdiction) → Bool` *(Strict Preemption Order)*
* **Rule Property Access Invariant**: All rule-level properties are accessed strictly via direct dot-projections on the `Rule` record (`r.id`, `r.priority`, `r.elements`, `r.modality`, `r.action`, `r.obligor`, `r.obligee`, `r.consequence`).

#### Action Algebra, Duality & Equational Projections
* `atomPos : (name : String, actor : OptionAgent) → Action`
* `atomNeg : (name : String, actor : OptionAgent) → Action`
* `joint : (action1 : Action, action2 : Action) → Action` *(Concurrent Conduct: α ⊗ β)*
* `elective : (action1 : Action, action2 : Action) → Action` *(Alternative Conduct: α ⊕ β)*
* `~ : (action : Action) → Action` *(Jural Dual Involution Operator)*
* `ACNF : (action : Action) → Action` *(Action Canonical Normal Form Projection)*
* `≡_Σ : (action1 : Action, action2 : Action) → Prop` *(Semantic Action Equivalence Predicate)*
* `semanticActionEqBool : (action1 : Action, action2 : Action) → Bool` *(Decidable Action Equivalence Check)*

#### Element Constructors & Satisfaction Evaluators
* `RequireFact : (signal : M3, expected : M3) → Element`
* `RequirePower : (action : Action, obligor : Agent, obligee : Agent, expected : M3) → Element`
* `RequireDuty : (action : Action, obligor : Agent, obligee : Agent, expected : M3) → Element`
* `CheckElement : (element : Element, jur : Jurisdiction) → M3`
* `ElementsSatisfied : (rule : Rule, jur : Jurisdiction) → M3`

#### M3 Logic Functions, Defeat & Connectives
* `cond : (condition : M3, if_true : M3, if_false : M3) → M3` *(McCarthy Sequential Conditional)*
* `not_M3 : (p : M3) → M3` *(Universal Involutive Monotonic Negation)*
* `and_K : (p : M3, q : M3) → M3` *(Strong Kleene Symmetric Conjunction)*
* `or_K : (p : M3, q : M3) → M3` *(Strong Kleene Symmetric Disjunction)*
* `and_K_all : (elements : List(M3)) → M3` *(Quantified Kleene Conjunction)*
* `or_K_all : (elements : List(M3)) → M3` *(Quantified Kleene Disjunction)*
* `Conflicts : (r₁ : Rule, r₂ : Rule) → Bool` *(Pairwise Rule Incompatibility Predicate)*
* `IsDefeated : (rule : Rule, jur : Jurisdiction) → M3` *(Circumscriptive Rule Defeater Predicate)*
* `EffectiveCondition : (rule : Rule, jur : Jurisdiction) → M3` *(Defeasible Dynamic Antecedent Operator)*

#### First-Order Jural Relations (Conduct)
* `Duty : (action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`
* `Claim : (action : Action, obligee : Agent, obligor : Agent, jur : Jurisdiction) → M3`
* `Privilege : (action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`
* `NoRight : (action : Action, obligee : Agent, obligor : Agent, jur : Jurisdiction) → M3`

#### Second-Order Jural Relations (Competence)
* `Power : (action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`
* `Liability : (action : Action, obligee : Agent, obligor : Agent, jur : Jurisdiction) → M3`
* `Immunity : (action : Action, obligee : Agent, obligor : Agent, jur : Jurisdiction) → M3`
* `Disability : (action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`

#### Static Validation & Meta-Predicates (Tier-2 API)
* `ConsistentJurisdiction : (jur : Jurisdiction) → Prop` *(Axiom D Consistency)*
* `Jurisdiction_WF : (jur : Jurisdiction) → Prop` *(Theoretical Well-Formedness)*
* `ValidationError : Inductive Type` *(Diagnostic Error Constructors)*
* `validateJurisdiction : (jur : Jurisdiction) → Except(ValidationError, Unit)` *(Executable Static Analyzer)*
* `JurisdictionIsWellFormed : (jur : Jurisdiction) → Bool` *(Decidable Boolean Guard)*

---

## 2. Structural Definitions of `Element`, `Rule`, and `Jurisdiction`

To guarantee termination without semantic circularity, empirical boundary signals, institutional competence, and normative conduct prerequisites are stratified into distinct inductive constructors. Boundary signals enter the system as ground inputs in `M3`.

### 2.1. The Legal Element Inductive Sort (`Element`)
Rule prerequisites are first-order terms querying empirical boundary signals in `M3`, institutional powers, or primary duties:
```text
inductive Element where
  | RequireFact  : (signal : M3) → (expected : M3) → Element
  | RequirePower : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  | RequireDuty  : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
```

#### Denotational Semantics of Elements (`CheckElement`):
The verification of an individual element over a normative jurisdiction `jur` preserves definedness (`U`) when an empirical signal or sub-query is pending:
```text
CheckElement(RequireFact(signal, expected), jur) ≡
  cond(signal == expected, M3.T, cond(signal == M3.U, M3.U, M3.F))

CheckElement(RequirePower(act, obl, oblg, expected), jur) ≡
  let actual = Power(act, obl, oblg, jur)
  cond(actual == expected, M3.T, cond(actual == M3.U, M3.U, M3.F))

CheckElement(RequireDuty(act, obl, oblg, expected), jur) ≡
  let actual = Duty(act, obl, oblg, jur)
  cond(actual == expected, M3.T, cond(actual == M3.U, M3.U, M3.F))
```

#### Evaluation of the Element Checklist (`ElementsSatisfied`):
A rule's prerequisite checklist evaluates via quantified Strong Kleene conjunction over its element list:
```text
ElementsSatisfied(r : Rule, jur : Jurisdiction) : M3 ≡
  and_K_all [ CheckElement(e, jur) | e ∈ r.elements ]
```
*(Where an unconditional rule with `r.elements = []` yields `and_K_all([]) = M3.T`).*

---

### 2.2. The `Rule` Record Sort
Every rule commands a directed Hohfeldian relation between an `obligor` and an `obligee` concerning an `action`. Whether the rule attaches a First-Order Conduct obligation or a Second-Order Competence power is parameterized by `modality`:

```text
structure Rule where
  id          : String
  priority    : Priority
  elements    : List Element
  modality    : Modality
  action      : Action
  obligor     : Agent
  obligee     : Agent
  consequence : M3
```

#### Agential Role Semantics across Modalities:
* Under `modality = Modality.Duty`: `obligor` is bound to perform or forbear `action` for the benefit of `obligee`.
* Under `modality = Modality.Power`: `obligor` is legally empowered to alter the legal standing of `obligee` via institutional `action`.

---

### 2.3. The `Jurisdiction` Record Sort
A `Jurisdiction` represents an autonomous, immutable, ranked normative order:
```text
structure Jurisdiction where
  id       : String
  priority : Priority
  rules    : List Rule
```

#### Canonical Projections:
* `RulesOf(jur) ≡ jur.rules`
* `JurisdictionPriorityOf(jur) ≡ jur.priority`

---

### 2.4. Priority Stratification and Well-Formed Jurisdictions (`jur ∈ Jurisdiction_WF`)

Rather than exposing internal lexicographic mechanics, H-KM3 relies on an intuitive preemption ordering:

* **Jurisdictional Stratification (`HasPrecedenceOver`)**: A rule `r₁` in `jur₁` strictly preempts `r₂` in `jur₂` (`HasPrecedenceOver(r₁, r₂, jur)`) if its jurisdiction has a higher priority rank (*Lex Superior*), or, within the same jurisdiction, if `r₁.priority > r₂.priority` (*Lex Specialis*):
  ```text
  HasPrecedenceOver(r₁, r₂, jur) ⟺
    (jur₁.priority > jur₂.priority) ∨
    (jur₁.priority = jur₂.priority ∧ r₁.priority > r₂.priority)
  ```

* **Well-Formedness Guarantees**: A jurisdiction `jur` is well-formed (`jur ∈ Jurisdiction_WF`) iff:

  1. **Local Priority Injectivity**:
     ```text
     ∀ r₁, r₂ ∈ jur.rules: (r₁ ≠ r₂) ⟹ (r₁.priority ≠ r₂.priority)
     ```
     *(No two distinct rules in the same jurisdiction share the same local priority rank).*

  2. **Conflict Decidability**:
     ```text
     ∀ r₁, r₂ ∈ jur.rules:
       (r₁ ≠ r₂ ∧ Conflicts(r₁, r₂) = true)
       ⟹ (HasPrecedenceOver(r₁, r₂, jur) ∨ HasPrecedenceOver(r₂, r₁, jur))
     ```
     *(Conflicting rules always possess strictly distinct relative precedence, eliminating antinomic ties).*

  3. **Acyclic Extended Normative Dependencies**:
     Let G* = (V, E) be the extended directed dependency graph where V = `jur.rules`, and a directed edge `(r₁ → r₂)` exists iff:
     * **Prerequisite Edge**: An element in `r₁.elements` queries a duty (`RequireDuty`) or power (`RequirePower`) commanded by `r₂`; **OR**
     * **Defeat Edge**: `Conflicts(r₁, r₂) = true` and `HasPrecedenceOver(r₂, r₁, jur)` (evaluating `IsDefeated(r₁, jur)` depends on the standing of its higher-priority adversary `r₂`).

     A jurisdiction satisfies Invariant 3 iff:
     ```text
     No directed cycle exists in G* (the transitive closure of G* is strictly irreflexive).
     ```

These guarantees ensure that recursive element detachment is well-founded, eliminating direct circular definitions, cross-contract recursions, and defeat-prerequisite deadlocks.

---

## 3. Action Term Algebra (Σ)

Conduct terms belong to the inductive term algebra `Action`, parameterized by an optional agential attribution (`OptionAgent`):

```text
inductive OptionAgent where
  | None : OptionAgent         -- Delegable conduct / assignable performance
  | Some : Agent → OptionAgent -- Personal covenant / intuitu personae

inductive Action where
  | atomPos  : String → OptionAgent → Action -- Affirmative conduct / Institutional act
  | atomNeg  : String → OptionAgent → Action -- Forbearance / Institutional refraining
  | joint    : Action → Action → Action       -- Concurrent composite acts: α ⊗ β
  | elective : Action → Action → Action       -- Alternative elective acts: α ⊕ β
```

### Jural Dual Operator (Involution: ~)
The dual of an action is defined structurally:
* `~(atomPos(name, actor)) ≡ atomNeg(name, actor)`
* `~(atomNeg(name, actor)) ≡ atomPos(name, actor)`
* `~(joint(α, β)) ≡ elective(~α, ~β)`
* `~(elective(α, β)) ≡ joint(~α, ~β)`

* **Theorem (`dual_involution`)**:
  `∀ α : Action, ~(~α) = α`

---

### 3.1. Action Equational Theory & Canonical Normal Form (ACNF)

To ensure deterministic semantic equivalence across commutative, associative, and idempotent composite conduct, the action algebra `Σ` is governed by an equational theory:

#### The Equational Theory of Actions (ACI):
1. **Double Negation Elimination**: `~(~α) ≡ α`
2. **Associativity of Composition**:
   * `joint(joint(α, β), γ) ≡ joint(α, joint(β, γ))`
   * `elective(elective(α, β), γ) ≡ elective(α, elective(β, γ))`
3. **Commutativity of Composition**:
   * `joint(α, β) ≡ joint(β, α)`
   * `elective(α, β) ≡ elective(β, α)`
4. **Idempotence of Performance**:
   * `joint(α, α) ≡ α`
   * `elective(α, α) ≡ α`
5. **De Morgan Conduct Duality**:
   * `~(joint(α, β)) ≡ elective(~α, ~β)`
   * `~(elective(α, β)) ≡ joint(~α, ~β)`

#### Definition (Canonical Normal Form `ACNF`):
`ACNF(α)` denotes the unique, irreducible normal form of `α` obtained via the confluent, strongly terminating term rewriting system induced by the ACI equations.

#### Definition (Semantic Action Equivalence `≡_Σ`):
Two action terms `α, β ∈ Action` are semantically equivalent iff their unique canonical normal forms are identical:
```text
α ≡_Σ β ⟺ ACNF(α) = ACNF(β)
```
* **Equivalence Properties (Derived Theorems)**:
  * `semanticActionEq_refl  : ∀ α, α ≡_Σ α`
  * `semanticActionEq_symm  : ∀ α β, α ≡_Σ β → β ≡_Σ α`
  * `semanticActionEq_trans : ∀ α β γ, α ≡_Σ β → β ≡_Σ γ → α ≡_Σ γ`

---

## 4. The Eight Hohfeldian Jural Relations

All legal relations are directed functions parameterized by an actor, a counterparty, and a normative `Jurisdiction`.

```text
       FIRST-ORDER (CONDUCT)                 SECOND-ORDER (COMPETENCE)

     Duty ◄─────────────► Claim             Power ◄─────────────► Liability
      ▲                     ▲                 ▲                     ▲
      │ Jural               │ Jural           │ Jural               │ Jural
      │ Opposites           │ Opposites       │ Opposites           │ Opposites
      ▼                     ▼                 ▼                     ▼
  Privilege ◄───────────► NoRight          Immunity ◄───────────► Disability
```

### First-Order Layer: Conduct (Actions)

#### 1. Duty
* **Signature**: `Duty(action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`
* **Semantics**: Derived inductively across composite actions and resolved against primary rules where `r.modality = Modality.Duty`.
* **Hohfeldian Correlative (Claim-Right)**:
  ```text
  Claim(α, B, A, jur) ≡ Duty(α, A, B, jur)
  ```

#### 2. Privilege (Liberty)
* **Signature**: `Privilege(action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`
* **Semantics**: Evaluates to `T` iff the actor does not owe an active duty to the counterparty to refrain from `action`:
  ```text
  Privilege(α, A, B, jur) ≡ not_M3(Duty(~α, A, B, jur))
  ```
* **Hohfeldian Correlative (No-Right)**:
  ```text
  NoRight(α, B, A, jur) ≡ Privilege(α, A, B, jur)
  ```

---

### Second-Order Layer: Competence (Institutional State Mutations)

#### 3. Power
* **Signature**: `Power(action : Action, obligor : Agent, obligee : Agent, jur : Jurisdiction) → M3`
* **Semantics**: Derived inductively across composite actions and resolved against secondary rules where `r.modality = Modality.Power`. Evaluates to `T` iff `obligor` holds undefeated competence over `obligee` for `action`.
* **Hohfeldian Correlative (Liability)**:
  ```text
  Liability(α, B, A, jur) ≡ Power(α, A, B, jur)
  ```

#### 4. Immunity
* **Signature**: `Immunity(action : Action, obligee : Agent, obligor : Agent, jur : Jurisdiction) → M3`
* **Semantics**: Evaluates to `T` iff the counterparty (`obligor`) lacks active legal power over `obligee`:
  ```text
  Immunity(α, B, A, jur) ≡ not_M3(Power(α, A, B, jur))
  ```
* **Hohfeldian Correlative (Disability)**:
  ```text
  Disability(α, A, B, jur) ≡ Immunity(α, B, A, jur)
  ```

---

## 4.1. Dynamic Normative Detachment Engines

Both `Duty` and `Power` derive compositionally by scoping applicable rules and taking the supremum under relative rule precedence. Because normative dependencies are strictly acyclic in well-formed jurisdictions, dynamic evaluation is provably well-founded without circularity.

### 1. Applicable Rule Scoping
For a target modality `m ∈ {Modality.Duty, Modality.Power}`, action `α`, obligor `A`, obligee `B`, and jurisdiction `jur`:
```text
ApplicableRules(m : Modality, α : Action, A : Agent, B : Agent, jur : Jurisdiction) ≡
  [ r ∈ jur.rules | r.modality == m ∧ r.obligor == A ∧ r.obligee == B ∧ ACNF(r.action) == ACNF(α) ]
```

### 2. Active Rule Selection & Priority Supremum
The set of active rules contains those whose element checklists are verified and whose higher-precedence defeaters are falsified:
```text
ActiveRules(m, α, A, B, jur) ≡
  [ r ∈ ApplicableRules(m, α, A, B, jur) | ElementsSatisfied(r, jur) == M3.T ∧ IsDefeated(r, jur) == M3.F ]
```
When `ActiveRules` is non-empty, the uniquely detached rule is its maximum under relative priority:
```text
r_top ≡ argmax_{r ∈ ActiveRules(m, α, A, B, jur)} (r.priority)
```

### 3. Inductive Duty Evaluation
```text
Duty(α, A, B, jur) ≡
  match α with
  | Action.joint(X, Y) =>
      and_K(Duty(X, A, B, jur), Duty(Y, A, B, jur))
  | _ =>
      let R = ApplicableRules(Modality.Duty, α, A, B, jur)
      let R_active = ActiveRules(Modality.Duty, α, A, B, jur)
      if R_active ≠ [] then
        (argmax_{r ∈ R_active} r.priority).consequence
      else if ∃ r ∈ R, (ElementsSatisfied(r, jur) == M3.U ∧ IsDefeated(r, jur) ≠ M3.T) then
        M3.U -- Condition precedent pending / Skeptical suspension
      else
        M3.U -- Dormant / unsatisfied
```

### 4. Inductive Power Evaluation
```text
Power(α, A, B, jur) ≡
  match α with
  | Action.joint(X, Y) =>
      and_K(Power(X, A, B, jur), Power(Y, A, B, jur))
  | _ =>
      let R = ApplicableRules(Modality.Power, α, A, B, jur)
      let R_active = ActiveRules(Modality.Power, α, A, B, jur)
      if R_active ≠ [] then
        (argmax_{r ∈ R_active} r.priority).consequence
      else if ∃ r ∈ R, (ElementsSatisfied(r, jur) == M3.U ∧ IsDefeated(r, jur) ≠ M3.T) then
        M3.U -- Condition precedent pending / Skeptical suspension
      else
        M3.U -- Dormant / unsatisfied
```

---

## 5. Foundational Axiom and Fundamental Metatheorems

The mathematical foundation of the H-KM3 relational type system is anchored by **exactly one non-logical algebraic axiom** governing conduct terms.

All other relational properties—including concurrent conduct homomorphisms, Hohfeldian dualities, paradox dissolutions, conflict isolation laws, and consistency guarantees—are **constructively proven theorems** (or direct corollaries of jurisdiction well-formedness invariants).

---

### 5.1. The Solitary Foundational System Axiom

#### Axiom 1: Non-Self-Duality of Conduct (`acnf_not_self_dual`)
An action and its jural dual (`~α`) can never possess identical canonical normal forms. Conduct and its jural prohibition are mutually exclusive in the action algebra `Σ`:
```text
axiom acnf_not_self_dual (α : Action) :
  ACNF α ≠ ACNF (~α)
```
*(Every other algebraic rule in H-KM3 is derived constructively without postulating further axioms).*

---

### 5.2. Theorem Group 1: Conjunction Product Homomorphisms

Concurrent conduct distributes homomorphically over deontic and competence modalities under Strong Kleene conjunction. In the Lean 4 reference implementation, both statements are constructive definitional theorems proven by reflexivity (`rfl`).

#### Theorem 1A: Duty Conjunction Product Homomorphism (`theorem_duty_conjunction_product`)
```text
theorem theorem_duty_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
  Duty (Action.joint X Y) A B jur = and_K (Duty X A B jur) (Duty Y A B jur)
```

#### Theorem 1B: Power Conjunction Product Homomorphism (`theorem_power_conjunction_product`)
```text
theorem theorem_power_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
  Power (Action.joint X Y) A B jur = and_K (Power X A B jur) (Power Y A B jur)
```

---

### 5.3. Theorem Group 2: Complete Hohfeldian Structural Identities

The classic Hohfeldian tables of correlatives and opposites derive directly as constructive structural identities across both relational layers.

#### Theorem 2A: First-Order Correlative Identity (Claim-Duty)
```text
theorem hohfeld_claim_duty_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
  Claim α B A jur = Duty α A B jur
```

#### Theorem 2B: First-Order Jural Opposites (Privilege and No-Right)
Privilege is the negation of a duty to refrain, and No-Right is the exact correlative of Privilege:
```text
theorem hohfeld_privilege_duty_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
  Privilege α A B jur = not_M3 (Duty (~α) A B jur)

theorem hohfeld_noright_privilege_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
  NoRight α B A jur = Privilege α A B jur

theorem hohfeld_noright_claim_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
  NoRight α B A jur = not_M3 (Claim (~α) B A jur)
```

#### Theorem 2C: Second-Order Correlative Identity (Liability-Power)
```text
theorem hohfeld_liability_power_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
  Liability α B A jur = Power α A B jur
```

#### Theorem 2D: Second-Order Jural Opposites (Immunity and Disability)
Immunity is the absence of counterparty legal power, and Disability is the exact correlative of Immunity:
```text
theorem hohfeld_immunity_power_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
  Immunity α B A jur = not_M3 (Power α A B jur)

theorem hohfeld_disability_immunity_correlative (α : Action) (A B : Agent) (jur : Jurisdiction) :
  Disability α A B jur = Immunity α B A jur

theorem hohfeld_disability_liability_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
  Disability α A B jur = not_M3 (Liability α B A jur)
```

---

### 5.4. Theorem Group 3: Axiom D Deontic and Competence Soundness

A jurisdiction `jur` is consistent (`ConsistentJurisdiction jur`) iff it is well-formed, free of simultaneous duties over dual actions, and free of simultaneous assertion and revocation of power:
```text
def ConsistentJurisdiction (jur : Jurisdiction) : Prop :=
  Jurisdiction_WF jur ∧
  (∀ α A B, ¬ (Duty α A B jur = M3.T ∧ Duty (~α) A B jur = M3.T)) ∧
  (∀ α A B, ¬ (Power α A B jur = M3.T ∧ Power α A B jur = M3.F))
```

#### Theorem 3A: First-Order Axiom D Duty Soundness (`theorem_axiom_d_duty`)
In any consistent jurisdiction, it is impossible for affirmative conduct and its dual forbearance to be concurrently mandatory:
```text
theorem theorem_axiom_d_duty (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
  and_K (if Duty α A B jur == M3.T then M3.T else M3.F)
        (if Duty (~α) A B jur == M3.T then M3.T else M3.F) = M3.F
```

#### Theorem 3B: Second-Order Axiom D Power Soundness (`theorem_axiom_d_power`)
Institutional competence can never simultaneously evaluate to active competence (`T`) and revocation (`F`):
```text
theorem theorem_axiom_d_power (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
  and_K (if Power α A B jur == M3.T then M3.T else M3.F)
        (if Power α A B jur == M3.F then M3.T else M3.F) = M3.F
```

#### Theorem 3C: Jural Incompatibility of Opposites
Active claims exclude counterparty privileges over dual actions, and active powers exclude counterparty disabilities:
```text
theorem claim_privilege_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
  ¬ (Claim α B A jur = M3.T ∧ Privilege (~α) A B jur = M3.T)

theorem power_disability_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
  ¬ (Power α A B jur = M3.T ∧ Disability α A B jur = M3.T)
```

---

### 5.5. Theorem Group 4: Conflict Scoping, Modality Isolation & Non-Self-Defeat

#### Theorem 4A: Strict Priority Asymmetry (`priority_asymmetry`)
Relative rule precedence is strictly asymmetric:
```text
theorem priority_asymmetry (p1 p2 : Priority) :
  (Priority.gt p1 p2 = true ∧ Priority.gt p2 p1 = true) ↔ False
```

#### Theorem 4B: Modality Isolation (`isolation_modality`)
Primary conduct duties and secondary competence powers never conflict:
```text
theorem isolation_modality (r₁ r₂ : Rule) (h : r₁.modality ≠ r₂.modality) :
  Conflicts r₁ r₂ = false
```

#### Theorem 4C: Remedial Action Independence / Forrester Shield (`isolation_action`)
Rules commanding distinct non-dual conduct terms never enter conflict:
```text
theorem isolation_action (r₁ r₂ : Rule)
    (h1 : ACNF r₁.action ≠ ACNF r₂.action)
    (h2 : ACNF r₁.action ≠ ACNF (~r₂.action)) :
  Conflicts r₁ r₂ = false
```

#### Theorem 4D: Non-Self-Defeat (`non_self_defeat`)
By Axiom 1 (`acnf_not_self_dual`), no rule can ever conflict with or defeat itself:
```text
theorem non_self_defeat (r : Rule) :
  Conflicts r r = false
```

---

### 5.6. Theorem Group 5: Deontic Paradox Dissolution (The Ross & Competence Shields)

Alternative elective conduct (`α ⊕ β`) is a term in `Σ`, not a logical disjunction of modalities. Having a duty or power over `X` does not entail a duty or power over `X ⊕ Y`.

#### Theorem 5A: The Ross Shield for Duty (`theorem_ross_shield_duty`)
Constructively proven: A duty to mail a letter does not imply a duty to mail or burn it:
```text
theorem theorem_ross_shield_duty :
  ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
    Duty (Action.elective X Y) A B jur ≠ or_K (Duty X A B jur) (Duty Y A B jur)
```

#### Theorem 5B: The Competence Shield for Power (`theorem_ross_shield_power`)
Constructively proven: Competence over an elective portfolio is independent of competence over its constituents:
```text
theorem theorem_ross_shield_power :
  ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
    Power (Action.elective X Y) A B jur ≠ or_K (Power X A B jur) (Power Y A B jur)
```

---

### 5.7. Theorem Group 6: Compositional Jural Distributions over Action Algebra

#### Theorem 6A: Claim Distribution over Concurrent Conduct
```text
theorem claim_joint_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
  Claim (Action.joint X Y) B A jur = and_K (Claim X B A jur) (Claim Y B A jur)
```

#### Theorem 6B: Privilege Distribution over Elective Conduct
Privilege over elective conduct distributes as the dual conjunction of refraining from both options:
```text
theorem privilege_elective_distribution (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
  Privilege (Action.elective X Y) A B jur =
    not_M3 (and_K (Duty (~X) A B jur) (Duty (~Y) A B jur))
```

#### Theorem 6C: Privilege Non-Distributivity over Concurrent Conduct
Constructively proven: Liberty to perform individual acts does not entail liberty to perform them concurrently:
```text
theorem privilege_joint_non_distributivity :
  ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
    Privilege (Action.joint X Y) A B jur ≠ and_K (Privilege X A B jur) (Privilege Y A B jur)
```

#### Theorem 6D: No-Right Distribution over Concurrent Conduct
```text
theorem noright_joint_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
  NoRight (Action.joint X Y) B A jur = not_M3 (Duty (Action.elective (~X) (~Y)) A B jur)
```

#### Theorem 6E: Immunity Non-Distributivity over Elective Transitions
Constructively proven: Immunity against an elective mutation cannot be reduced to the conjunction of atomic powers:
```text
theorem immunity_elective_non_distributivity :
  ∃ (X Y : Action) (B A : Agent) (jur : Jurisdiction),
    Immunity (Action.elective X Y) B A jur ≠ not_M3 (and_K (Power X A B jur) (Power Y A B jur))
```

---

### 5.8. Theorem Group 7: Institutional Nullity and Operational Termination

#### Theorem 7A: Hartian Institutional Nullity Metatheorem (`hartian_institutional_nullity`)
An unauthorized legal act executed without active second-order competence (`Power ≠ M3.T`) reduces strictly to an institutional identity transformation (a legal nullity):
```text
theorem hartian_institutional_nullity {σ : Type}
    (Δ : Action → Agent → Agent → Jurisdiction → σ → σ)
    (guard : ∀ α obl oblg jur st, Power α obl oblg jur ≠ M3.T → Δ α obl oblg jur st = st)
    (α : Action) (A B : Agent) (jur : Jurisdiction) (st : σ)
    (hUnauthorized : Power α A B jur ≠ M3.T) :
  Δ α A B jur st = st
```

#### Theorem 7B: Total Operational Evaluation Termination
Every dynamic evaluation query over `Duty` and `Power` evaluates to a unique, well-defined value in `M3` in finite steps without divergence:
```text
theorem duty_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
  ∃ (result : M3), Duty α A B jur = result

theorem power_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
  ∃ (result : M3), Power α A B jur = result
```

---

### 5.9. Structural Well-Formedness Corollaries (Invariant Projections)

The following properties are not freestanding mathematical discoveries; they are **direct projections of the well-formedness invariants** (`Jurisdiction_WF jur`) governing valid normative orders:

* **Corollary 1 (Preemption Decidability)**: Conflicting rules always possess strictly distinct relative precedence, eliminating antinomic ties:
  ```text
  ∀ r₁ r₂ ∈ jur.rules, (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) ⟹
    (HasPrecedenceOver r₁ r₂ jur ∨ HasPrecedenceOver r₂ r₁ jur)
  ```
* **Corollary 2 (Direct Irreflexivity / No 1-Cycles)**: No rule can depend on its own consequence:
  ```text
  ∀ r ∈ jur.rules, ¬ RuleDependsOn jur r r
  ```
* **Corollary 3 (Mutual Exclusion / No 2-Cycles)**: Mutual dependencies between pairs of rules are impossible:
  ```text
  ∀ r₁ r₂ ∈ jur.rules, ¬ (RuleDependsOn jur r₁ r₂ ∧ RuleDependsOn jur r₂ r₁)
  ```
* **Corollary 4 (Defeat-Prerequisite Loop Impossibility)**: A higher-priority defeater rule cannot depend on the duty or power established by the subordinate rule it defeats. Any such cyclical drafting is rejected statically by `Jurisdiction_WF`.

---

## 6. The Defeasible Root Primitive and Connectives

### 6.1. The Root Primitive: McCarthy Sequential Conditional (`cond`)
```text
cond(c : M3, t : M3, f : M3) : M3 ≡
  match c with
  | M3.T => t
  | M3.F => f
  | M3.U => M3.U
```
* **Legal Gating Invariant**: Operative conditions precedent and contractual triggers are expressed natively via `cond(condition, consequence, M3.U)`. When a condition precedent fails (`F`) or is unverified (`U`), the consequence safely resolves to dormant (`U`) without creating false breaches.

### 6.2. Universal Involutive Strict Monotonic Negation (`not_M3`)
```text
not_M3(M3.T) ≡ M3.F
not_M3(M3.F) ≡ M3.T
not_M3(M3.U) ≡ M3.U
```
* **Theorem (`not_M3_involutive`)**: `∀ x : M3, not_M3(not_M3(x)) = x`

---

### 6.3. Symmetric Declarative Connectives (Strong Kleene K3)

#### Kleene Conjunction: `and_K`
```text
and_K(M3.F, _) ≡ M3.F
and_K(_, M3.F) ≡ M3.F
and_K(M3.T, M3.T) ≡ M3.T
and_K(_, _) ≡ M3.U
```

#### Kleene Disjunction: `or_K`
```text
or_K(M3.T, _) ≡ M3.T
or_K(_, M3.T) ≡ M3.T
or_K(M3.F, M3.F) ≡ M3.F
or_K(_, _) ≡ M3.U
```

#### Quantified Conjunction & Disjunction over Lists:
```text
and_K_all(l : List(M3)) : M3 ≡
  if l.any (· == M3.F) then M3.F
  else if l.all (· == M3.T) then M3.T
  else M3.U

or_K_all(l : List(M3)) : M3 ≡
  if l.any (· == M3.T) then M3.T
  else if l.all (· == M3.F) then M3.F
  else M3.U
```

#### De Morgan & Commutativity Laws (Proven Theorems):
* `theorem demorgan_and_K (p q : M3) : not_M3 (and_K p q) = or_K (not_M3 p) (not_M3 q)`
* `theorem demorgan_or_K (p q : M3) : not_M3 (or_K p q) = and_K (not_M3 p) (not_M3 q)`
* `theorem and_K_comm (p q : M3) : and_K p q = and_K q p`
* `theorem or_K_comm (p q : M3) : or_K p q = or_K q p`

---

### 6.4. Circumscriptive Rule Defeat & Defeasible Detachment

#### The Targeted Defeater Predicate (`IsDefeated`):
A rule `r` is defeated in jurisdiction `jur` iff there exists a conflicting rule in `jur.rules` of strictly higher precedence whose elements are verified:
```text
IsDefeated(r : Rule, jur : Jurisdiction) : M3 ≡
  or_K_all [ ElementsSatisfied(r', jur) | r' ∈ jur.rules,
             HasPrecedenceOver(r', r, jur) ∧ Conflicts(r', r) = true ]
```

#### The Defeasible Effective Condition Operator:
```text
EffectiveCondition(r : Rule, jur : Jurisdiction) : M3 ≡
  and_K(ElementsSatisfied(r, jur), not_M3(IsDefeated(r, jur)))
```

---

### Connective Comparison Truth Table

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

## 7. Summary Table: Stratified Jurisprudence to Formal Logic

| Legal Concept | H-KM3 Formal Notation | Formal Status & Mathematical Semantics |
| :--- | :--- | :--- |
| **Truth Lattice (M3)** | `{T, F, U}` | McCarthy definedness truth lattice: `T` = Active/Compliant, `F` = Breached/Revoked, `U` = Dormant/Excused. |
| **Agential Sort** | `Agent` | Sort of legal persons (`Alice`, `Bob`, `Client`, `Provider`, or `custom(String)`). |
| **Agential Attribution**| `OptionAgent ::= None \| Some(A)` | Distinguishes delegable conduct (`None`) from personal covenants / *intuitu personae* (`Some(A)`). |
| **Discrete Priority** | `Priority ≡ ℤ ∪ {+∞, -∞}` | Extended discrete integer ranks supporting limits `{+∞, -∞}` and total preemption order. |
| **Stratified Precedence**| `HasPrecedenceOver(r₁, r₂, jur)` | Strict, well-founded preemption order establishing jurisdictional (*lex superior*) and intra-jurisdictional (*lex specialis*) precedence. |
| **The Normative Order** | `Jurisdiction ≡ ⟨id, priority, rules⟩` | Autonomous, immutable formal legal order pairing a jurisdiction priority rank with an active rule list. |
| **Prerequisite Elements**| `Element` | First-order terms querying empirical boundary signals (`RequireFact`), powers (`RequirePower`), or duties (`RequireDuty`). |
| **Unified Rule Structure**| `Rule ≡ ⟨id, prio, elems, modality, action, obl, oblg, csq⟩` | Cartesian record attaching a Hohfeldian modality between an obligor and obligee for an action. |
| **Jural Modality** | `Modality ::= Duty \| Power` | Foundational sort distinguishing first-order conduct obligations from second-order competence powers. |
| **Active Duty** | `Duty(α, A, B, jur) = T` | Dynamic query evaluated across active rules (`ActiveRules`) and resolved via argmax under relative precedence. |
| **Claim-Right** | `Claim(α, B, A, jur) ≡ Duty(...)` | Hohfeldian correlative theorem; exact semantic aliasing. |
| **Privilege (Liberty)** | `Privilege(α, A, B, jur) ≡ not_M3(...)` | Jural opposite theorem; negation of duty to refrain (`~α`), evaluated via universal involutive monotonic negation. |
| **Legal Power** | `Power(α, A, B, jur) = T` | Derived second-order competence authorizing `A` to alter `B`'s status via `α`. |
| **Liability** | `Liability(α, B, A, jur) ≡ Power(...)` | Hohfeldian correlative theorem of power. |
| **Immunity Shield** | `Immunity(α, B, A, jur) ≡ not_M3(...)` | Jural opposite theorem of liability; absence of counterparty power establishes immunity. |
| **Disability** | `Disability(α, A, B, jur) ≡ Immunity(...)` | Hohfeldian correlative theorem of immunity (`Immunity(α, B, A, jur)`). |
| **Non-Self-Duality** | `ACNF α ≠ ACNF (~α)` | **Axiom 1**: Mutually exclusive canonical forms between conduct and dual forbearance. |
| **Duty Product Homomorphism** | `Duty(joint) = and_K(...)` | **Axiom 2**: Product homomorphism over concurrent conduct for `Duty`. |
| **Power Product Homomorphism** | `Power(joint) = and_K(...)` | **Axiom 3**: Product homomorphism over concurrent conduct for `Power`. |
| **Conflict Scoping** | `Conflicts(r₁, r₂ : Rule) : Bool` | Pairwise boolean filter isolating preemption to identical modalities, parties, and contradictory actions or consequences. |
| **Remedial Independence**| `isolation_action` | Theorem: Secondary remedial sanctions never defeat primary conduct terms. |
| **Modality Isolation** | `isolation_modality` | Theorem: Primary duties and secondary powers never enter mutual conflict. |
| **Non-Self-Defeat** | `non_self_defeat` | Theorem: Proves `Conflicts(r, r) = false` via Axiom 1. |
| **Circumscriptive Defeat**| `IsDefeated(r, jur) = T` | Preemptive defeater suppressing an obligation or power to `U` without asserting breach (`F`). |
| **The Ross Shield** | `Duty(elective) ≠ or_K(...)` | Theorem: Decouples alternative action algebra from logical disjunction, dissolving Ross's Paradox. |
| **Hartian Nullity** | `hartian_institutional_nullity` | Theorem: Unauthorized exercise of secondary power strictly yields an identity transformation. |
| **Axiom D Consistency** | `ConsistentJurisdiction(jur)` | Theorem: Provable absence of normative contradictions across all stratified jurisdictions. |

---

## 8. Theoretical Computational Complexity: O(N²) Bound

This section establishes that the theoretical upper bound on both **Static Well-Formedness Validation** and **Dynamic Normative Detachment** is strictly **O(N²)**, where N is the number of rules in a jurisdiction.

While the Lean 4 reference interpreter relies on pure, unmemoized structural recursion to optimize for equational clarity and proof transparency, the underlying relational semantics admit an optimal dynamic programming schedule bounded by O(N²).

---

### 8.1. Parameterization and Cost Model

Let J be a jurisdiction.
* **N = |J.rules|**: Total number of rules in J.
* **K = max_{r ∈ J.rules} |r.elements|**: Maximum elements per rule checklist. Contractual conditions are bounded drafting constants, so K = O(1).
* **Action Normalization**: For a fixed term signature Σ, Action Canonical Normal Form (ACNF) reduction and semantic equivalence checks (`α ≡_Σ β`) run in O(1) relative to N.

---

### 8.2. Static Validation Complexity: O(N²)

Static validation verifies the three structural invariants before execution:

1. **Invariant 1 (Local Priority Injectivity)**: Checking that distinct rules have distinct local priorities across N rules requires pairwise checks (N(N - 1)/2) or sorting in **O(N log N) ⊆ O(N²)**.
2. **Invariant 2 (Conflict Decidability)**: Evaluating `Conflicts(r₁, r₂)` and verifying priority asymmetry across all unordered rule pairs requires N(N - 1)/2 checks of cost O(1), executing in **O(N²)**.
3. **Invariant 3 (Acyclicity of G\*)**: The extended dependency graph G\* = (V, E) is defined over |V| = N:
   * **Prerequisite Edges (E_prereq)**: Each rule contains at most K elements querying other rules, yielding |E_prereq| ≤ K · N = O(N) edges.
   * **Defeat Edges (E_defeat)**: Conflicting rule pairs with strict precedence generate at most |E_defeat| ≤ N(N - 1)/2 = O(N²) edges.
   * **Total Graph Size**: |V| = N and |E| = |E_prereq| + |E_defeat| ≤ O(N²).
   * **Cycle Check**: Testing acyclicity via Tarjan’s SCC or Kahn’s topological sort runs in O(|V| + |E|) = **O(N²)**.

Summing all checks yields an overall static validation complexity of **O(N²)**.

---

### 8.3. Dynamic Detachment Complexity: O(N²)

In the Lean 4 formalization, `Duty` and `Power` recurse structurally down prerequisite and defeat chains on the call stack without caching. However, because **Invariant 3 guarantees that G\* is a Directed Acyclic Graph (DAG)**, execution admits an optimal dynamic programming schedule over a reverse topological ordering π of G\*:

1. **Topological Sort**: Ordering the vertices of G\* runs in O(|V| + |E|) = O(N²).
2. **Bottom-Up Element Evaluation**: Visiting rules along π, evaluating `ElementsSatisfied(r)` reads precomputed prerequisite values from a memoization table in O(1). Across all N rules, this costs N · O(K) = **O(N)**.
3. **Bottom-Up Defeat Evaluation**: Evaluating `IsDefeated(r)` requires taking the Kleene disjunction over incoming defeat edges. Across the entire traversal, each defeat edge is inspected exactly once:

   ∑_{r ∈ V} deg_in^defeat(r) = |E_defeat| ≤ **O(N²)**

4. **Priority Supremum**: Scanning applicable active rules and selecting the maximum priority rule via argmax runs in **O(N)**.

Total dynamic detachment under memoization: O(N²) + O(N) + O(N²) + O(N) = **O(N²)**.

---

### 8.4. Theorem: Computational Complexity Upper Bound

**Theorem 5 (O(N²) Upper Bound).**
*Let 𝒥 be a jurisdiction with N rules, with K = O(1) elements per rule. Then:*
1. *Deciding 𝒥 ∈ Jurisdiction_WF (Invariants 1, 2, and 3) has time complexity O(N²).*
2. *For any well-formed jurisdiction 𝒥, the dynamic detachment of any of the eight Hohfeldian relations has time complexity O(N²).*

*Proof Sketch.*
* *Clause 1*: By Section 8.2, Invariant 1 runs in O(N log N), Invariant 2 inspects N(N - 1)/2 pairs in O(N²), and Invariant 3 runs cycle detection on G\* with |V| = N and |E| ≤ O(N²) in O(|V| + |E|) = O(N²). Static validation is thus bounded by O(N²).
* *Clause 2*: By Invariant 3, G\* contains no directed cycles. Detachment over G\* is isomorphic to DAG dynamic programming. Memoizing intermediate values along a topological order guarantees that no edge in G\* is evaluated more than once. Total evaluation time is bounded by the edge cardinality |E| ≤ O(N²).
* *Hohfeldian Reductions*: Correlatives (`Claim`, `Liability`) are direct semantic aliases, and opposites (`Privilege`, `NoRight`, `Immunity`, `Disability`) are single O(1) involutions (`not_M3`) over `Duty` or `Power`. Hence, the O(N²) bound holds uniformly across all eight relations. ■

---

### 8.5. Mechanized Proof vs. Theoretical Bound

| Lean 4 Mechanized Proof Implementation | Theoretical Bound |
| :--- | :--- |
| **Invariants 1 & 2**: Unfolded pairwise recursive list traversals over structural records | **O(N²)** |
| **Invariant 3**: Structural inductive reachability and transitive closure search over G\* | **O(N²)** |
| **Detachment Engine**: Unmemoized structural recursion prioritizing proof transparency | **O(N²)** |
| **Hohfeldian Duals**: Direct function compositions and involutive operators (`not_M3`) | **O(1)** |
| **Overall Pipeline**: End-to-end mechanized validation and query detachment | **O(N²)** |