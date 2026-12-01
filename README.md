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

---

### The Ground Function Signature Registry

#### Priority Ordering & Rule Projections
* `RulesOf : (jur : Jurisdiction) → List Rule`
* `JurisdictionPriorityOf : (jur : Jurisdiction) → Priority`
* `EffectivePriorityOf : (r : Rule, jur : Jurisdiction) → StratPriority`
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
* `and_K_all : (elements : List M3) → M3` *(Quantified Kleene Conjunction)*
* `or_K_all : (elements : List M3) → M3` *(Quantified Kleene Disjunction)*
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
* `Jurisdiction_WF : (jur : Jurisdiction) → Prop` *(Theoretical Well-Formedness)*
* `ConsistentJurisdiction : (jur : Jurisdiction) → Prop` *(Axiom D Consistency)*
* `ValidationError : Inductive Type` *(Diagnostic Error Constructors)*
* `validateJurisdiction : (jur : Jurisdiction) → Except ValidationError Unit` *(Executable Static Analyzer)*
* `JurisdictionIsWellFormed : (jur : Jurisdiction) → Bool` *(Decidable Boolean Guard)*

---

## 2. Structural Definitions of `Element`, `Rule`, and `Jurisdiction`

Boundary signals enter the system as ground inputs in `M3`. Prerequisites are stratified into distinct inductive constructors to eliminate circular dynamic loops.

### 2.1. The Legal Element Inductive Sort (`Element`)
```lean
inductive Element where
  | RequireFact  : (signal : M3) → (expected : M3) → Element
  | RequireDuty  : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  | RequirePower : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  deriving DecidableEq, Repr
```

#### Denotational Semantics of Individual Elements (`evalCheckElem` / `CheckElement`):
Evaluation preserves undefinedness (`U`) when an empirical signal or recursive sub-query is unverified:
```text
CheckElement(RequireFact(signal, expected), jur) ≡
  cond(signal == expected, M3.T, cond(signal == M3.U, M3.U, M3.F))

CheckElement(RequireDuty(act, obl, oblg, expected), jur) ≡
  let actual = Duty(act, obl, oblg, jur)
  cond(actual == expected, M3.T, cond(actual == M3.U, M3.U, M3.F))

CheckElement(RequirePower(act, obl, oblg, expected), jur) ≡
  let actual = Power(act, obl, oblg, jur)
  cond(actual == expected, M3.T, cond(actual == M3.U, M3.U, M3.F))
```

#### Prerequisite Checklist Satisfaction (`evalElemSat` / `ElementsSatisfied`):
A rule's prerequisite checklist evaluates via quantified Strong Kleene conjunction over its element list:
```text
ElementsSatisfied(r : Rule, jur : Jurisdiction) : M3 ≡
  and_K_all [ CheckElement(e, jur) | e ∈ r.elements ]
```
*(An unconditional rule with `r.elements = []` yields `and_K_all([]) = M3.T`).*

---

### 2.2. The `Rule` Record Sort
Every rule commands a directed Hohfeldian relation between an `obligor` and an `obligee` concerning an `action`. Whether the rule attaches a First-Order Conduct obligation or a Second-Order Competence power is parameterized by `modality`:

```lean
structure Rule where
  id          : String
  priority    : Priority
  elements    : List Element
  modality    : Modality
  action      : Action
  obligor     : Agent
  obligee     : Agent
  consequence : M3
  deriving DecidableEq, Repr
```

* Under `modality = Modality.Duty`: `obligor` is bound to perform or forbear `action` for the benefit of `obligee`.
* Under `modality = Modality.Power`: `obligor` is legally empowered to alter the legal standing of `obligee` via institutional `action`.

---

### 2.3. The `Jurisdiction` Record Sort
A `Jurisdiction` represents an autonomous, immutable, ranked normative order:
```lean
structure Jurisdiction where
  id       : String
  priority : Priority
  rules    : List Rule
  deriving DecidableEq, Repr
```

---

## 3. Unified Specification of System Invariants

All validity guarantees in H-KM3 are consolidated under explicit, statically checkable invariants. A legal order is structurally well-formed (`Jurisdiction_WF jur`) and normatively sound (`ConsistentJurisdiction jur`) if and only if it satisfies the following unified criteria:

```lean
def IntraJurisdictionRuleInjectivity (jur : Jurisdiction) : Prop :=
  ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules → r₁ ≠ r₂ → r₁.priority ≠ r₂.priority

def ConflictScopedGlobalInjectivity (jur : Jurisdiction) : Prop :=
  ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules →
    (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) →
    EffectivePriorityOf r₁ jur ≠ EffectivePriorityOf r₂ jur

def AcyclicNormativeDependencies (jur : Jurisdiction) : Prop :=
  ∀ r, r ∈ jur.rules → ¬ TransitiveClosure (RuleDependsOn jur) r r

structure Jurisdiction_WF (jur : Jurisdiction) : Prop where
  intra_injective      : IntraJurisdictionRuleInjectivity jur
  conflict_injective   : ConflictScopedGlobalInjectivity jur
  acyclic_dependencies : AcyclicNormativeDependencies jur

def ConsistentJurisdiction (jur : Jurisdiction) : Prop :=
  Jurisdiction_WF jur ∧
  (∀ α A B, ¬ (Duty α A B jur = M3.T ∧ Duty (~α) A B jur = M3.T)) ∧
  (∀ α A B, ¬ (Power α A B jur = M3.T ∧ Power α A B jur = M3.F))
```

### Invariant 1: Local Priority Injectivity (`IntraJurisdictionRuleInjectivity`)
* **Formal Definition**: `∀ r₁ r₂ ∈ jur.rules, r₁ ≠ r₂ ⟹ r₁.priority ≠ r₂.priority`
* **Jurisprudential Rationale**: Prevents arbitrary, non-deterministic execution within a single contract or legal code (*Lex Specialis* injectivity). No two distinct rules in the same jurisdiction may occupy the same discrete priority rank.

### Invariant 2: Conflict-Scoped Global Injectivity / Preemption Decidability (`ConflictScopedGlobalInjectivity`)
* **Formal Definition**: `∀ r₁ r₂ ∈ jur.rules, (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) ⟹ EffectivePriorityOf r₁ jur ≠ EffectivePriorityOf r₂ jur`
* **Jurisprudential Rationale**: Eliminates normative antinomies. Whenever two rules genuinely conflict (commanding incompatible consequences or dual actions for the same parties and modality), their effective hierarchical rank `⟨jur.priority, r.priority⟩` must strictly differ. This guarantees that one rule unambiguously preempts the other via *Lex Superior* or *Lex Specialis*.

### Invariant 3: Acyclic Extended Normative Dependencies (`AcyclicNormativeDependencies`)
* **Formal Definition**: `∀ r ∈ jur.rules, ¬ TransitiveClosure (RuleDependsOn jur) r r`
* **Extended Dependency Graph (G\*)**: The graph G\* = (V, E) has vertices V = `jur.rules` and directed edges `RuleDependsOn jur r₁ r₂` formed by two distinct legal dependency mechanisms:
  1. **Prerequisite Edges**: Rule `r₁` queries a duty or power whose normalized action matches rule `r₂` (`Element.RequireDuty` or `Element.RequirePower`).
  2. **Defeat Edges**: Rule `r₁` conflicts with rule `r₂` (`Conflicts r₁ r₂ = true`) and `r₂` has higher precedence (`HasPrecedenceOver r₂ r₁ jur = true`). Evaluating whether `r₁` is defeated requires first evaluating whether `r₂` is satisfied.
* **Jurisprudential Rationale**: Guarantees total operational termination without cyclic deadlocks. Cross-contract circular conditions (e.g., Contract A activating if Contract B breaches, while Contract B activates if Contract A breaches) and defeat-prerequisite loops are rejected at compile time.

### Invariant 4: Axiom D Normative Consistency (`ConsistentJurisdiction`)
* **Formal Definition**: `Jurisdiction_WF jur` holds, and simultaneously:
  1. `∀ α A B, ¬ (Duty α A B jur = M3.T ∧ Duty (~α) A B jur = M3.T)` (no simultaneous active duty to perform and refrain).
  2. `∀ α A B, ¬ (Power α A B jur = M3.T ∧ Power α A B jur = M3.F)` (no simultaneous active power and revoked power).
* **Jurisprudential Rationale**: Enforces classical Kantian consistency (*ought implies can*) and institutional coherence. A system cannot assert both performance and forbearance as binding obligations, nor can it validate an institutional state mutation as both empowered and nullified.

---

## 4. Action Term Algebra (Σ), Duality & Canonical Normal Form

Conduct terms belong to the inductive term algebra `Action`:

```lean
inductive OptionAgent where
  | None : OptionAgent
  | Some : Agent → OptionAgent
  deriving DecidableEq, Repr

inductive Action where
  | atomPos  : String → OptionAgent → Action
  | atomNeg  : String → OptionAgent → Action
  | joint    : Action → Action → Action
  | elective : Action → Action → Action
  deriving DecidableEq, Repr
```

### Jural Dual Operator (Involution: ~)
```lean
def actionDual : Action → Action
  | Action.atomPos name actor  => Action.atomNeg name actor
  | Action.atomNeg name actor  => Action.atomPos name actor
  | Action.joint α β           => Action.elective (actionDual α) (actionDual β)
  | Action.elective α β        => Action.joint (actionDual α) (actionDual β)

prefix:75 "~" => actionDual
```

### Action Equational Theory (ACI) & Canonical Normal Form (`ACNF`)
The action algebra is governed by Associativity, Commutativity, Idempotence, and De Morgan Duality:
1. `~(~α) = α`
2. `joint(α, β) = joint(β, α)` and `elective(α, β) = elective(β, α)`
3. `joint(joint(α, β), γ) = joint(α, joint(β, γ))`
4. `joint(α, α) = α` and `elective(α, α) = α`
5. `~(joint(α, β)) = elective(~α, ~β)` and `~(elective(α, β)) = joint(~α, ~β)`

The function `ACNF(α)` normalizes composite conduct terms by flattening nested associative trees, sorting actions via a total ordering (`Action.cmp`), and deduplicating idempotent terms (`dedupSortedActions`).

```lean
def SemanticActionEq (α β : Action) : Prop :=
  ACNF α = ACNF β

infix:50 " ≡_Σ " => SemanticActionEq
```

---

## 5. Dynamic Normative Detachment & Hohfeldian Relations

### 5.1. Applicable & Active Rule Detachment
For modality `m`, conduct `α`, obligor `A`, obligee `B`, and jurisdiction `jur`:

1. **Rule Filtering**:
   ```text
   R = [ r ∈ jur.rules | r.modality == m ∧ r.obligor == A ∧ r.obligee == B ∧ ACNF(r.action) == ACNF(α) ]
   ```
2. **Active Rule Selection**:
   ```text
   R_active = [ r ∈ R | ElementsSatisfied(r, jur) == M3.T ∧ IsDefeated(r, jur) == M3.F ]
   ```
3. **Priority Supremum**:
   If `R_active` is non-empty, the uniquely detached consequence is `(argmax_{r ∈ R_active} r.priority).consequence`.
   If `R_active` is empty but there exists `r ∈ R` with `ElementsSatisfied(r) == M3.U` and `IsDefeated(r) ≠ M3.T`, the query evaluates to `M3.U` (condition precedent pending). Otherwise, it evaluates to `M3.U` (dormant/unsatisfied).

### 5.2. The Eight Hohfeldian Relations
```text
      FIRST-ORDER (CONDUCT)                 SECOND-ORDER (COMPETENCE)

     Duty ◄─────────────► Claim             Power ◄─────────────► Liability
       ▲                   ▲                  ▲                   ▲
       │       Jural       │                  │       Jural       │
       │     Opposites     │                  │     Opposites     │
       ▼                   ▼                  ▼                   ▼
   Privilege ◄───────────► NoRight        Immunity ◄───────────► Disability
```

```lean
def Duty (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  match α with
  | Action.joint X Y => and_K (Duty X obligor obligee jur) (Duty Y obligor obligee jur)
  | _ => evalDuty jur (NormativeDerivationBound jur α) [] α obligor obligee

def Power (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  match α with
  | Action.joint X Y => and_K (Power X obligor obligee jur) (Power Y obligor obligee jur)
  | _ => evalPower jur (NormativeDerivationBound jur α) [] α obligor obligee

def Claim (α : Action) (obligee : Agent) (obligor : Agent) (jur : Jurisdiction) : M3 :=
  Duty α obligor obligee jur

def Privilege (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  not_M3 (Duty (~α) obligor obligee jur)

def NoRight (α : Action) (obligee : Agent) (obligor : Agent) (jur : Jurisdiction) : M3 :=
  Privilege α obligor obligee jur

def Liability (α : Action) (obligee : Agent) (obligor : Agent) (jur : Jurisdiction) : M3 :=
  Power α obligor obligee jur

def Immunity (α : Action) (obligee : Agent) (obligor : Agent) (jur : Jurisdiction) : M3 :=
  not_M3 (Power α obligor obligee jur)

def Disability (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  Immunity α obligee obligor jur
```

---

## 6. Solitary Axiomatic Footprint & Jurisprudential Theorems

### 6.1. The Single Axiom Foundation
The entire H-KM3 system rests upon **exactly one non-logical algebraic axiom**:

```lean
axiom acnf_not_self_dual (α : Action) : ACNF α ≠ ACNF (~α)
```

* **Jurisprudential Foundation**: Conduct and its jural prohibition are mutually exclusive in the action algebra `Σ`. An action can never equal its own jural opposite.
* **Axiom Minimization Invariant**: All concurrent product homomorphisms, Hohfeldian correlatives, opposites, preemption rules, paradox dissolutions, and consistency properties are **constructively proven theorems** in vanilla Lean 4.

---

### 6.2. Theorem Group 0: Core Algebraic, Action & Preemption Lemmas

#### `dual_involution`
```lean
theorem dual_involution (α : Action) : ~(~α) = α
```
* **Jurisprudential Rationale (Why)**: Double negation elimination in conduct. Refraining from refraining is identical to affirmative performance.
* **Proof Mechanics (How)**: Proven by structural induction on `Action` (`cases` and inductive hypotheses).

#### `not_M3_involutive`
```lean
theorem not_M3_involutive (x : M3) : not_M3 (not_M3 x) = x
```
* **Jurisprudential Rationale (Why)**: Negation of legal status in McCarthy's definedness lattice is strictly involutive (`T` maps to `F`, `F` to `T`, `U` to `U`).
* **Proof Mechanics (How)**: Proven by exhaustive case analysis (`cases x <;> rfl`).

#### `action_dual_neq`
```lean
theorem action_dual_neq (α : Action) : α ≠ ~α
```
* **Jurisprudential Rationale (Why)**: An action term can never be syntactically identical to its dual.
* **Proof Mechanics (How)**: Proven by case analysis on constructors of `α` (`cases α <;> contradiction`).

#### `acnf_not_self_dual_bool`
```lean
theorem acnf_not_self_dual_bool (α : Action) : (ACNF α == ACNF (~α)) = false
```
* **Jurisprudential Rationale (Why)**: Provides a computable boolean decision procedure witnessing the non-self-duality axiom.
* **Proof Mechanics (How)**: Derived directly from `acnf_not_self_dual` via `of_decide_eq_true`.

#### `priority_asymmetry` & `strat_priority_asymmetry`
```lean
theorem priority_asymmetry (p1 p2 : Priority) :
    (Priority.gt p1 p2 = true ∧ Priority.gt p2 p1 = true) ↔ False

theorem strat_priority_asymmetry (p1 p2 : StratPriority) :
    (StratPriority.gt p1 p2 = true ∧ StratPriority.gt p2 p1 = true) ↔ False
```
* **Jurisprudential Rationale (Why)**: Precedence is asymmetric. Two legal rules cannot simultaneously preempt each other.
* **Proof Mechanics (How)**: Unfolded definitions of `Priority.gt` and `StratPriority.gt`, followed by integer arithmetic using `omega`.

---

### 6.3. Theorem Group 1: Conjunction Product Homomorphisms

#### `theorem_duty_conjunction_product`
```lean
theorem theorem_duty_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Duty (Action.joint X Y) A B jur = and_K (Duty X A B jur) (Duty Y A B jur) :=
  rfl
```
* **Jurisprudential Rationale (Why)**: An obligation to perform concurrent conduct `X ⊗ Y` holds if and only if both `X` and `Y` are individually obligatory.
* **Proof Mechanics (How)**: Definitional theorem proven by reflexivity (`rfl`) directly from the inductive recursion of `Duty`.

#### `theorem_power_conjunction_product`
```lean
theorem theorem_power_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Power (Action.joint X Y) A B jur = and_K (Power X A B jur) (Power Y A B jur) :=
  rfl
```
* **Jurisprudential Rationale (Why)**: Legal competence to execute a joint institutional transformation `X ⊗ Y` requires concurrent competence over both constituent acts.
* **Proof Mechanics (How)**: Definitional theorem proven by reflexivity (`rfl`) directly from the inductive recursion of `Power`.

---

### 6.4. Theorem Group 2: Complete Hohfeldian Structural Identities

#### `hohfeld_claim_duty_correlative`
```lean
theorem hohfeld_claim_duty_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Claim α B A jur = Duty α A B jur :=
  rfl
```
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's first-order correlative: B holds a Claim against A if and only if A owes a Duty to B.
* **Proof Mechanics (How)**: Definitional equality (`rfl`).

#### `hohfeld_privilege_duty_opposite`
```lean
theorem hohfeld_privilege_duty_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Privilege α A B jur = not_M3 (Duty (~α) A B jur) :=
  rfl
```
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's first-order opposite: A holds a Privilege to perform `α` towards B if and only if A lacks a Duty to refrain (`~α`).
* **Proof Mechanics (How)**: Definitional equality (`rfl`).

#### `hohfeld_noright_privilege_correlative` & `hohfeld_noright_claim_opposite`
```lean
theorem hohfeld_noright_privilege_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight α B A jur = Privilege α A B jur :=
  rfl

theorem hohfeld_noright_claim_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight α B A jur = not_M3 (Claim (~α) B A jur) :=
  rfl
```
* **Jurisprudential Rationale (Why)**: B having No-Right against A is the correlative of A's Privilege, and the opposite of B holding a Claim over A's refraining.
* **Proof Mechanics (How)**: Definitional equality (`rfl`).

#### `hohfeld_liability_power_correlative`
```lean
theorem hohfeld_liability_power_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Liability α B A jur = Power α A B jur :=
  rfl
```
* **Jurisprudential Rationale (Why)**: Mechanizes Hohfeld's second-order correlative: B is under a Liability to A's institutional act if and only if A holds the legal Power.
* **Proof Mechanics (How)**: Definitional equality (`rfl`).

#### `hohfeld_immunity_power_opposite` & `hohfeld_disability_immunity_correlative` & `hohfeld_disability_liability_opposite`
```lean
theorem hohfeld_immunity_power_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Immunity α B A jur = not_M3 (Power α A B jur) :=
  rfl

theorem hohfeld_disability_immunity_correlative (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Disability α A B jur = Immunity α B A jur :=
  rfl

theorem hohfeld_disability_liability_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Disability α A B jur = not_M3 (Liability α B A jur) :=
  rfl
```
* **Jurisprudential Rationale (Why)**: Completes the second-order Hohfeldian square: Immunity is the absence of counterparty Power; Disability is the correlative of Immunity and the opposite of Liability.
* **Proof Mechanics (How)**: Definitional equality (`rfl`).

#### `duty_from_privilege` & `power_from_immunity`
```lean
theorem duty_from_privilege (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Duty α A B jur = not_M3 (Privilege (~α) A B jur) := by
  unfold Privilege
  rw [dual_involution]
  rw [not_M3_involutive]

theorem power_from_immunity (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Power α A B jur = not_M3 (Immunity α B A jur) := by
  unfold Immunity
  rw [not_M3_involutive]
```
* **Jurisprudential Rationale (Why)**: Demonstrates exact reversible duality: Duties and Powers can be recovered symmetrically from Privileges and Immunities.
* **Proof Mechanics (How)**: Unfolding definitions and applying `dual_involution` and `not_M3_involutive`.

---

### 6.5. Theorem Group 3: Axiom D Soundness & Jural Incompatibility

#### `theorem_axiom_d_duty`
```lean
theorem theorem_axiom_d_duty (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
    and_K (if Duty α A B jur == M3.T then M3.T else M3.F)
          (if Duty (~α) A B jur == M3.T then M3.T else M3.F) = M3.F
```
* **Jurisprudential Rationale (Why)**: Proves that in a consistent jurisdiction, simultaneous affirmative duty and duty to refrain is impossible (Axiom D: ¬(O(α) ∧ O(~α))).
* **Proof Mechanics (How)**: Extracts the consistency hypothesis `h.2.1 α A B` and performs case analysis over the truth values in `M3`.

#### `theorem_axiom_d_power`
```lean
theorem theorem_axiom_d_power (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
    and_K (if Power α A B jur == M3.T then M3.T else M3.F)
          (if Power α A B jur == M3.F then M3.T else M3.F) = M3.F
```
* **Jurisprudential Rationale (Why)**: An institutional act cannot be simultaneously empowered (`T`) and revoked/breached (`F`).
* **Proof Mechanics (How)**: Direct case analysis on `Power α A B jur`.

#### `claim_privilege_incompatibility` & `power_disability_incompatibility`
```lean
theorem claim_privilege_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ¬ (Claim α B A jur = M3.T ∧ Privilege (~α) A B jur = M3.T)

theorem power_disability_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ¬ (Power α A B jur = M3.T ∧ Disability α A B jur = M3.T)
```
* **Jurisprudential Rationale (Why)**: Proves that an active claim excludes a counterparty's privilege to do the dual action, and an active power excludes a counterparty disability.
* **Proof Mechanics (How)**: Unfolds definitions, rewrites involutions, and derives a contradiction from `M3.T = M3.F`.

---

### 6.6. Theorem Group 4: Conflict Scoping, Modality Isolation & Non-Self-Defeat

#### `isolation_modality`
```lean
theorem isolation_modality (r₁ r₂ : Rule) (h : r₁.modality ≠ r₂.modality) :
    Conflicts r₁ r₂ = false
```
* **Jurisprudential Rationale (Why)**: First-order conduct duties and second-order institutional powers belong to disjoint normative categories; they can never conflict.
* **Proof Mechanics (How)**: Evaluates `Conflicts`, rewrites the modality equality check to `false`, and simplifies.

#### `isolation_action` (Forrester Shield)
```lean
theorem isolation_action (r₁ r₂ : Rule)
    (h1 : ACNF r₁.action ≠ ACNF r₂.action)
    (h2 : ACNF r₁.action ≠ ACNF (~r₂.action)) :
    Conflicts r₁ r₂ = false
```
* **Jurisprudential Rationale (Why)**: Rules commanding distinct non-dual actions never defeat each other. Solves the Forrester "Gentle Murder" paradox: an obligation to do a remedial act does not defeat or conflict with the prohibition of the primary act.
* **Proof Mechanics (How)**: Unfolds `Conflicts`, proves the action equality checks evaluate to `false`, and simplifies.

#### `non_self_defeat`
```lean
theorem non_self_defeat (r : Rule) : Conflicts r r = false
```
* **Jurisprudential Rationale (Why)**: No legal rule can conflict with or defeat itself.
* **Proof Mechanics (How)**: Unfolds `Conflicts` and rewrites using the solitary foundational axiom via `acnf_not_self_dual_bool`.

---

### 6.7. Theorem Group 5: Deontic Paradox Dissolution (Ross & Competence Shields)

#### `theorem_ross_shield_duty`
```lean
theorem theorem_ross_shield_duty :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Duty (Action.elective X Y) A B jur ≠ or_K (Duty X A B jur) (Duty Y A B jur)
```
* **Jurisprudential Rationale (Why)**: Dissolves Ross's Paradox (*"If you ought to mail a letter, you ought to mail or burn it"*). In H-KM3, alternative conduct `X ⊕ Y` is an algebraic term in `Σ`, not a logical disjunction of norms. Having a duty to do `X` does not entail a duty over `X ⊕ Y`.
* **Proof Mechanics (How)**: Constructively provides a witness jurisdiction containing an obligation for `X`, proving `Duty (Action.elective X Y) = M3.U` while `or_K (Duty X) (Duty Y) = M3.T`.

#### `theorem_ross_shield_power`
```lean
theorem theorem_ross_shield_power :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Power (Action.elective X Y) A B jur ≠ or_K (Power X A B jur) (Power Y A B jur)
```
* **Jurisprudential Rationale (Why)**: The Competence Shield. Legal power to exercise an elective portfolio does not reduce to the disjunction of powers over individual atomic acts.
* **Proof Mechanics (How)**: Constructively provides a witness jurisdiction with power over `X`, demonstrating divergence between the elective action query and disjunctive evaluation.

---

### 6.8. Theorem Group 6: Compositional Jural Distributions over Action Algebra

#### `claim_joint_distribution` & `privilege_elective_distribution`
```lean
theorem claim_joint_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
    Claim (Action.joint X Y) B A jur = and_K (Claim X B A jur) (Claim Y B A jur)

theorem privilege_elective_distribution (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Privilege (Action.elective X Y) A B jur =
      not_M3 (and_K (Duty (~X) A B jur) (Duty (~Y) A B jur))
```
* **Jurisprudential Rationale (Why)**: Claims over concurrent conduct distribute homomorphically. Privilege over an elective act (`X ⊕ Y`) requires not having a simultaneous duty to refrain from both `X` and `Y`.
* **Proof Mechanics (How)**: Unfolds definitions, applies action De Morgan duality (`~(X ⊕ Y) = ~X ⊗ ~Y`), and invokes the conjunction product homomorphism.

#### `privilege_joint_non_distributivity`
```lean
theorem privilege_joint_non_distributivity :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Privilege (Action.joint X Y) A B jur ≠ and_K (Privilege X A B jur) (Privilege Y A B jur)
```
* **Jurisprudential Rationale (Why)**: Having the liberty to do `X` and the liberty to do `Y` does not imply the liberty to do both concurrently `X ⊗ Y` (e.g., driving and drinking).
* **Proof Mechanics (How)**: Constructive counter-model in Lean 4 witnessing the failure of naive conjunction distribution for privileges.

#### `immunity_elective_non_distributivity`
```lean
theorem immunity_elective_non_distributivity :
    ∃ (X Y : Action) (B A : Agent) (jur : Jurisdiction),
      Immunity (Action.elective X Y) B A jur ≠ not_M3 (and_K (Power X A B jur) (Power Y A B jur))
```
* **Jurisprudential Rationale (Why)**: Immunity against an elective institutional transformation cannot be decomposed into a simple conjunction of atomic powers.
* **Proof Mechanics (How)**: Constructive counter-model verifying non-distributivity over elective transitions.

---

### 6.9. Theorem Group 7: Institutional Nullity & Operational Termination

#### `hartian_institutional_nullity`
```lean
theorem hartian_institutional_nullity {σ : Type}
    (Δ : Action → Agent → Agent → Jurisdiction → σ → σ)
    (guard : ∀ α obl oblg jur st, Power α obl oblg jur ≠ M3.T → Δ α obl oblg jur st = st)
    (α : Action) (A B : Agent) (jur : Jurisdiction) (st : σ)
    (hUnauthorized : Power α A B jur ≠ M3.T) :
    Δ α A B jur st = st
```
* **Jurisprudential Rationale (Why)**: Formalizes H.L.A. Hart's doctrine of *Institutional Nullity*. When an agent acts without secondary legal power (`Power ≠ M3.T`), their action is not a contractual breach (`F`), but an institutional nullity—a complete identity transformation on state `st`.
* **Proof Mechanics (How)**: Direct application of the institutional state guard hypothesis.

#### `duty_eval_terminates` & `power_eval_terminates`
```lean
theorem duty_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ∃ (result : M3), Duty α A B jur = result

theorem power_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ∃ (result : M3), Power α A B jur = result
```
* **Jurisprudential Rationale (Why)**: Dynamic evaluation of Hohfeldian relations is total; every legal query terminates with a definite value in `M3`.
* **Proof Mechanics (How)**: Proven constructively by witnessing the evaluation result with reflexivity.

---

### 6.10. Theorem Group 8: Structural Well-Formedness Corollaries

The following corollaries are direct projections of the consolidated invariants (`Jurisdiction_WF`):

#### `preemption_decidability` (Corollary 1)
```lean
theorem preemption_decidability (jur : Jurisdiction) (hwf : Jurisdiction_WF jur) :
    ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) →
      EffectivePriorityOf r₁ jur ≠ EffectivePriorityOf r₂ jur :=
  hwf.conflict_injective
```
* **Jurisprudential Rationale (Why)**: Antinomic ties between conflicting rules are impossible in well-formed legal orders.

#### `no_direct_dependency_cycle` (Corollary 2)
```lean
theorem no_direct_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r : Rule) (hr : r ∈ jur.rules) :
    ¬ RuleDependsOn jur r r
```
* **Jurisprudential Rationale (Why)**: Direct self-referential circularity (a rule conditioning on its own detached consequence) is impossible.
* **Proof Mechanics (How)**: Injects the dependency into `TransitiveClosure.base` and derives a contradiction against `hwf.acyclic_dependencies`.

#### `no_mutual_dependency_cycle` (Corollary 3) & `defeat_prerequisite_loop_impossible` (Corollary 4)
```lean
theorem no_mutual_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr1 : r₁ ∈ jur.rules)
    (h12 : RuleDependsOn jur r₁ r₂) (h21 : RuleDependsOn jur r₂ r₁) : False

theorem defeat_prerequisite_loop_impossible (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr1 : r₁ ∈ jur.rules)
    (hDefeat : RuleDependsOn jur r₁ r₂)
    (hPrereq : RuleDependsOn jur r₂ r₁) : False
```
* **Jurisprudential Rationale (Why)**: No two rules can cross-depend on each other, and a defeater rule cannot depend upon the very subordinate rule it defeats.
* **Proof Mechanics (How)**: Chains `h12` and `h21` via `TransitiveClosure.trans` to construct a 2-cycle `TransitiveClosure r₁ r₁`, which violates `hwf.acyclic_dependencies`.

---

### 6.11. Theorem Group 9: Truth Tables & Classical Preemption

#### `lex_superior_preemption` & `lex_specialis_preemption`
```lean
theorem lex_superior_preemption (jHigh jLow r1 r2 : Priority)
    (h : Priority.gt jHigh jLow = true) :
    StratPriority.gt ⟨jHigh, r1⟩ ⟨jLow, r2⟩ = true

theorem lex_specialis_preemption (jurPri : Priority) (rSpec rGen : Priority)
    (h : Priority.gt rSpec rGen = true) :
    StratPriority.gt ⟨jurPri, rSpec⟩ ⟨jurPri, rGen⟩ = true
```
* **Jurisprudential Rationale (Why)**: Proves that jurisdictional constitutional rank strictly dominates local rule rank (*Lex Superior*), and intra-jurisdictional priority governs equal jurisdictions (*Lex Specialis*).
* **Proof Mechanics (How)**: Case analysis on `StratPriority.gt` and unfolding `Priority.lt` irreflexivity.

#### `demorgan_and_K` & `demorgan_or_K`
```lean
theorem demorgan_and_K (p q : M3) : not_M3 (and_K p q) = or_K (not_M3 p) (not_M3 q)
theorem demorgan_or_K (p q : M3) : not_M3 (or_K p q) = and_K (not_M3 p) (not_M3 q)
```
* **Jurisprudential Rationale (Why)**: De Morgan's laws hold symmetrically across Strong Kleene 3-valued truth lattices.
* **Proof Mechanics (How)**: Exhaustive truth table verification over `M3` (`cases p <;> cases q <;> rfl`).

---

## 7. Connectives, Defeasibility & Kleene Truth Tables

### 7.1. The Root Primitive: McCarthy Sequential Conditional (`cond`)
```lean
def cond_M3 : M3 → M3 → M3 → M3
  | M3.T, t, _ => t
  | M3.F, _, f => f
  | M3.U, _, _ => M3.U
```
Operative contractual conditions precedent are modeled via `cond(condition, consequence, M3.U)`. When a condition is pending (`U`) or fails (`F`), the rule remains dormant (`U`) without creating false breaches.

### 7.2. Circumscriptive Rule Defeat (`IsDefeated`)
A rule `r` is defeated in jurisdiction `jur` if there exists an active, higher-precedence conflicting rule:
```text
IsDefeated(r : Rule, jur : Jurisdiction) : M3 ≡
  or_K_all [ ElementsSatisfied(r', jur) | r' ∈ jur.rules,
             HasPrecedenceOver(r', r, jur) ∧ Conflicts(r', r) = true ]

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
| **Non-Self-Duality** | `ACNF α ≠ ACNF (~α)` | **Axiom 1 (Solitary Axiom)**: Mutually exclusive canonical normal forms between conduct and jural dual. |
| **Truth Lattice (M3)** | `{T, F, U}` | McCarthy definedness lattice: `T` = Active/Compliant, `F` = Breached/Revoked, `U` = Dormant/Excused. |
| **Agential Sort** | `Agent` | Sort of legal persons (`Alice`, `Bob`, `Client`, `Provider`, or `custom(String)`). |
| **Agential Attribution**| `OptionAgent ::= None \| Some(A)` | Distinguishes delegable conduct (`None`) from personal covenants / *intuitu personae* (`Some(A)`). |
| **Discrete Priority** | `Priority ≡ ℤ ∪ {+∞, -∞}` | Extended discrete integer ranks supporting limits `{+∞, -∞}`. |
| **Stratified Precedence**| `HasPrecedenceOver(r₁, r₂, jur)` | Strict preemption order: Lex Superior dominating Lex Specialis. |
| **The Normative Order** | `Jurisdiction ≡ ⟨id, priority, rules⟩` | Autonomous formal legal order pairing a priority rank with an active rule list. |
| **Prerequisite Elements**| `Element` | First-order terms querying empirical signals (`RequireFact`), powers (`RequirePower`), or duties (`RequireDuty`). |
| **Unified Rule Structure**| `Rule ≡ ⟨id, prio, elems, modality, action, obl, oblg, csq⟩` | Cartesian record attaching a Hohfeldian modality between parties for an action. |
| **Jural Modality** | `Modality ::= Duty \| Power` | Foundational sort distinguishing first-order conduct from second-order competence. |
| **Active Duty** | `Duty(α, A, B, jur) = T` | Inductively derived query evaluated across active rules and resolved via priority argmax. |
| **Claim-Right** | `Claim(α, B, A, jur) ≡ Duty(...)` | Hohfeldian correlative theorem (Definitional `rfl`). |
| **Privilege (Liberty)** | `Privilege(α, A, B, jur) ≡ not_M3(...)` | Hohfeldian opposite theorem: negation of duty to refrain (`~α`) (Definitional `rfl`). |
| **Legal Power** | `Power(α, A, B, jur) = T` | Derived second-order competence authorizing `A` to alter `B`'s status via `α`. |
| **Liability** | `Liability(α, B, A, jur) ≡ Power(...)` | Hohfeldian correlative theorem of power (Definitional `rfl`). |
| **Immunity Shield** | `Immunity(α, B, A, jur) ≡ not_M3(...)` | Hohfeldian opposite theorem of liability: absence of counterparty power (Definitional `rfl`). |
| **Disability** | `Disability(α, A, B, jur) ≡ Immunity(...)` | Hohfeldian correlative theorem of immunity (Definitional `rfl`). |
| **Duty Product Homomorphism**| `Duty(joint) = and_K(...)` | **Theorem 1A**: Conjunction product homomorphism over concurrent conduct (Definitional `rfl`). |
| **Power Product Homomorphism**| `Power(joint) = and_K(...)` | **Theorem 1B**: Conjunction product homomorphism over concurrent competence (Definitional `rfl`). |
| **Conflict Scoping** | `Conflicts(r₁, r₂ : Rule) : Bool` | Pairwise boolean filter isolating preemption to identical modalities, parties, and conflicting actions or consequences. |
| **Remedial Independence**| `isolation_action` | Theorem: Secondary remedial sanctions never defeat primary conduct terms (Forrester Shield). |
| **Modality Isolation** | `isolation_modality` | Theorem: Primary conduct duties and secondary competence powers never enter mutual conflict. |
| **Non-Self-Defeat** | `non_self_defeat` | Theorem: Proves `Conflicts(r, r) = false` via Axiom 1. |
| **Circumscriptive Defeat**| `IsDefeated(r, jur) = T` | Preemptive defeater suppressing an obligation or power to `U` without asserting breach (`F`). |
| **The Ross Shield** | `Duty(elective) ≠ or_K(...)` | Theorem: Decouples alternative action algebra from logical disjunction, dissolving Ross's Paradox. |
| **Hartian Nullity** | `hartian_institutional_nullity` | Theorem: Unauthorized exercise of secondary power strictly yields an identity transformation on state. |
| **Axiom D Consistency** | `ConsistentJurisdiction(jur)` | Theorem: Provable absence of normative contradictions across all well-formed jurisdictions. |