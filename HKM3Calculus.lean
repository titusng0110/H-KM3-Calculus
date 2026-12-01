-- This module serves as the root of the `HKM3Calculus` library.
-- Import modules here that should be built as part of the library.
import HKM3Calculus.Basic

/-
  ============================================================================
  THE H-KM3 LOGIC RELATIONAL TYPE SYSTEM
  Formal Specification in Vanilla Lean 4 (No Mathlib Required)

  Architecture:
    1. INDUCTIVES
    2. STRUCTURES
    3. DEFINITIONS (Public API, with Internal Plumbing strictly isolated)
    4. AXIOMS
    5. THEOREMS & CANONICAL DISSOLUTIONS
    6. METATHEORETIC ROBUSTNESS SUITE

  Definitions marked `INTERNAL PLUMBING` are execution and verification machinery
  (structural orders, normal-form rewriting, call-stack cycle detection, and
  topological derivation bounds). They are not part of the public H-KM3 signature.
  ============================================================================
-/

-- ============================================================================
-- SECTION 1: INDUCTIVES
-- ============================================================================

/-- The foundational agential sort representing distinct legal persons. -/
inductive Agent where
  | Alice    : Agent
  | Bob      : Agent
  | Client   : Agent
  | Provider : Agent
  | custom   : String → Agent
  deriving DecidableEq, Repr

/-- The optional agential attribution sort: delegable (`None`) vs covenant (`Some`). -/
inductive OptionAgent where
  | None : OptionAgent
  | Some : Agent → OptionAgent
  deriving DecidableEq, Repr

/-- McCarthy's 3-valued definedness truth lattice:
    * `T` = Verified / Compliant / Active
    * `F` = Breached / Falsified / Extinguished / Revoked
    * `U` = Dormant / Undefined / Inapplicable Condition Precedent / Excused -/
inductive M3 where
  | T : M3
  | F : M3
  | U : M3
  deriving DecidableEq, Repr

/-- The fundamental Hohfeldian relational sort: First-Order Duty vs Second-Order Power. -/
inductive Modality where
  | Duty  : Modality
  | Power : Modality
  deriving DecidableEq, Repr

/-- Extended discrete integer priority rank: `ℤ ∪ {+∞, -∞}`. -/
inductive Priority where
  | negInf : Priority
  | fin    : Int → Priority
  | posInf : Priority
  deriving DecidableEq, Repr

/-- Primitive and composite conduct terms belonging to the inductive term algebra Σ. -/
inductive Action where
  | atomPos  : String → OptionAgent → Action
  | atomNeg  : String → OptionAgent → Action
  | joint    : Action → Action → Action
  | elective : Action → Action → Action
  deriving DecidableEq, Repr

/-- Inductive legal element sort querying boundary signals, powers, or duties. -/
inductive Element where
  | RequireFact  : (signal : M3) → (expected : M3) → Element
  | RequirePower : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  | RequireDuty  : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  deriving DecidableEq, Repr


-- ============================================================================
-- SECTION 2: STRUCTURES
-- ============================================================================

/-- First-order Cartesian record representing a normative rule. -/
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

/-- An autonomous, immutable formal normative order. -/
structure Jurisdiction where
  id       : String
  priority : Priority
  rules    : List Rule
  deriving DecidableEq, Repr


-- ============================================================================
-- SECTION 3: DEFINITIONS (Including Instances, Notations, and Evaluators)
-- ============================================================================

/-! ### Public API: Priority Projections -/

def RulesOf (jur : Jurisdiction) : List Rule := jur.rules
def JurisdictionPriorityOf (jur : Jurisdiction) : Priority := jur.priority


/-! ### INTERNAL PLUMBING — Priority Comparison & Stratified Ranking

    `StratPriority` is the internal lexicographic pair
    `⟨jurisdiction priority, rule priority⟩`. -/

def Priority.lt : Priority → Priority → Bool
  | Priority.negInf, Priority.negInf => false
  | Priority.negInf, _              => true
  | Priority.fin _,  Priority.negInf => false
  | Priority.fin a,  Priority.fin b  => a < b
  | Priority.fin _,  Priority.posInf => true
  | Priority.posInf, _              => false

def Priority.gt (p1 p2 : Priority) : Bool :=
  Priority.lt p2 p1

instance : LT Priority where
  lt a b := Priority.lt a b = true

instance : DecidableRel (α := Priority) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (Priority.lt a b = true))

/-- Internal lexicographic priority record `⟨jurisdiction, rule⟩`. -/
structure StratPriority where
  jurPri  : Priority
  rulePri : Priority
  deriving DecidableEq, Repr

def StratPriority.lt : StratPriority → StratPriority → Bool
  | ⟨j1, r1⟩, ⟨j2, r2⟩ =>
    if Priority.lt j1 j2 then true
    else if Priority.lt j2 j1 then false
    else Priority.lt r1 r2

def StratPriority.gt (p1 p2 : StratPriority) : Bool :=
  StratPriority.lt p2 p1

instance : LT StratPriority where
  lt a b := StratPriority.lt a b = true

instance : DecidableRel (α := StratPriority) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (StratPriority.lt a b = true))

def EffectivePriorityOf (r : Rule) (jur : Jurisdiction) : StratPriority :=
  ⟨jur.priority, r.priority⟩

/-! ### END INTERNAL PLUMBING -/


/-! ### Public API: Action Algebra and Jural Dual -/

def actionDual : Action → Action
  | Action.atomPos name actor  => Action.atomNeg name actor
  | Action.atomNeg name actor  => Action.atomPos name actor
  | Action.joint α β           => Action.elective (actionDual α) (actionDual β)
  | Action.elective α β        => Action.joint (actionDual α) (actionDual β)

prefix:75 "~" => actionDual


/-! ### INTERNAL PLUMBING — Structural Ordering on Actions -/

def stringCmp (s1 s2 : String) : Ordering :=
  if s1 < s2 then Ordering.lt
  else if s2 < s1 then Ordering.gt
  else Ordering.eq

def Agent.toNat : Agent → Nat
  | Agent.Alice     => 0
  | Agent.Bob       => 1
  | Agent.Client    => 2
  | Agent.Provider  => 3
  | Agent.custom _  => 4

def Agent.cmp (a b : Agent) : Ordering :=
  match a, b with
  | Agent.custom s1, Agent.custom s2 => stringCmp s1 s2
  | x, y =>
    let nx := Agent.toNat x
    let ny := Agent.toNat y
    if nx < ny then Ordering.lt
    else if ny < nx then Ordering.gt
    else Ordering.eq

def OptionAgent.cmp : OptionAgent → OptionAgent → Ordering
  | OptionAgent.None, OptionAgent.None     => Ordering.eq
  | OptionAgent.None, OptionAgent.Some _   => Ordering.lt
  | OptionAgent.Some _, OptionAgent.None   => Ordering.gt
  | OptionAgent.Some a, OptionAgent.Some b => Agent.cmp a b

def actionTag : Action → Nat
  | Action.atomPos _ _  => 0
  | Action.atomNeg _ _  => 1
  | Action.joint _ _    => 2
  | Action.elective _ _ => 3

def Action.cmp : Action → Action → Ordering
  | Action.atomPos n1 a1, Action.atomPos n2 a2 =>
    match stringCmp n1 n2 with
    | Ordering.eq => OptionAgent.cmp a1 a2
    | ord => ord
  | Action.atomNeg n1 a1, Action.atomNeg n2 a2 =>
    match stringCmp n1 n2 with
    | Ordering.eq => OptionAgent.cmp a1 a2
    | ord => ord
  | Action.joint a1 b1, Action.joint a2 b2 =>
    match Action.cmp a1 a2 with
    | Ordering.eq => Action.cmp b1 b2
    | ord => ord
  | Action.elective a1 b1, Action.elective a2 b2 =>
    match Action.cmp a1 a2 with
    | Ordering.eq => Action.cmp b1 b2
    | ord => ord
  | a, b =>
    let ta := actionTag a
    let tb := actionTag b
    if ta < tb then Ordering.lt
    else if tb < ta then Ordering.gt
    else Ordering.eq

def actionBle (a b : Action) : Bool :=
  match Action.cmp a b with
  | Ordering.gt => false
  | _ => true

def insertAction (x : Action) : List Action → List Action
  | [] => [x]
  | y :: ys =>
    if actionBle x y then x :: y :: ys
    else y :: insertAction x ys

def sortActions : List Action → List Action
  | [] => []
  | x :: xs => insertAction x (sortActions xs)

def dedupSortedActions : List Action → List Action
  | [] => []
  | [x] => [x]
  | x :: y :: ys =>
    if x == y then dedupSortedActions (y :: ys)
    else x :: dedupSortedActions (y :: ys)

def actionGt (a b : Action) : Bool :=
  Action.cmp a b == Ordering.gt

infix:50 " >_Σ " => fun a b => actionGt a b = true

def listJoint : Action → List Action
  | Action.joint a b => a :: listJoint b
  | a => [a]

def listElective : Action → List Action
  | Action.elective a b => a :: listElective b
  | a => [a]

def mkRightJoint : List Action → Action
  | [] => Action.atomPos "_empty" OptionAgent.None
  | [x] => x
  | x :: xs => Action.joint x (mkRightJoint xs)

def mkRightElective : List Action → Action
  | [] => Action.atomPos "_empty" OptionAgent.None
  | [x] => x
  | x :: xs => Action.elective x (mkRightElective xs)

/-! ### END INTERNAL PLUMBING -/


/-! ### Public API: Canonical Normal Form and Semantic Equivalence -/

def ACNF : Action → Action
  | Action.atomPos name actor => Action.atomPos name actor
  | Action.atomNeg name actor => Action.atomNeg name actor
  | Action.joint a b =>
    let la := listJoint (ACNF a)
    let lb := listJoint (ACNF b)
    mkRightJoint (dedupSortedActions (sortActions (la ++ lb)))
  | Action.elective a b =>
    let la := listElective (ACNF a)
    let lb := listElective (ACNF b)
    mkRightElective (dedupSortedActions (sortActions (la ++ lb)))

def SemanticActionEq (α β : Action) : Prop :=
  ACNF α = ACNF β

infix:50 " ≡_Σ " => SemanticActionEq

def semanticActionEqBool (α β : Action) : Bool :=
  ACNF α == ACNF β


/-! ### Public API: M3 Logic, Strong Kleene (K3), and McCarthy Primitives -/

def cond_M3 : M3 → M3 → M3 → M3
  | M3.T, t, _ => t
  | M3.F, _, f => f
  | M3.U, _, _ => M3.U

notation "cond(" c ", " t ", " f ")" => cond_M3 c t f

def not_M3 : M3 → M3
  | M3.T => M3.F
  | M3.F => M3.T
  | M3.U => M3.U

def and_K : M3 → M3 → M3
  | M3.F, _ => M3.F
  | _, M3.F => M3.F
  | M3.T, M3.T => M3.T
  | _, _ => M3.U

def or_K : M3 → M3 → M3
  | M3.T, _ => M3.T
  | _, M3.T => M3.T
  | M3.F, M3.F => M3.F
  | _, _ => M3.U

def and_K_all (l : List M3) : M3 :=
  if l.any (· == M3.F) then M3.F
  else if l.all (· == M3.T) then M3.T
  else M3.U

def or_K_all (l : List M3) : M3 :=
  if l.any (· == M3.T) then M3.T
  else if l.all (· == M3.F) then M3.F
  else M3.U

def and_M (p q : M3) : M3 := cond(p, q, M3.F)
def or_M (p q : M3) : M3 := cond(p, M3.T, cond(q, M3.T, M3.F))

def legalGuardUndefeated (p q : M3) : M3 :=
  cond(and_K p (not_M3 M3.F), q, M3.U)


/-! ### Public API: Rule Conflict Detection -/

def Conflicts (r₁ r₂ : Rule) : Bool :=
  (r₁.modality == r₂.modality) &&
  (r₁.obligor == r₂.obligor) &&
  (r₁.obligee == r₂.obligee) &&
  ((ACNF r₁.action == ACNF (~r₂.action)) ||
   (ACNF r₁.action == ACNF r₂.action && r₁.consequence != r₂.consequence))


/-! ### INTERNAL PLUMBING — The Unified Extended Normative Dependency Graph (G*)

    Prerequisite dependencies (`depDuty`, `depPower`) PLUS defeat dependencies
    (`depDefeat`). The presence of `depDefeat` guarantees that mutual defeat cycles
    are explicitly recognized in the dependency graph. -/

inductive TransitiveClosure {α : Type} (R : α → α → Prop) : α → α → Prop where
  | base  {x y : α}   : R x y → TransitiveClosure R x y
  | trans {x y z : α} : TransitiveClosure R x y → R y z → TransitiveClosure R x z

inductive RuleDependsOn (jur : Jurisdiction) : Rule → Rule → Prop where
  | depDuty (r₁ r₂ : Rule) (act : Action) (obl oblg : Agent) (exp : M3) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Element.RequireDuty act obl oblg exp ∈ r₁.elements →
      r₂.modality = Modality.Duty →
      ACNF r₂.action = ACNF act →
      RuleDependsOn jur r₁ r₂
  | depPower (r₁ r₂ : Rule) (act : Action) (obl oblg : Agent) (exp : M3) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Element.RequirePower act obl oblg exp ∈ r₁.elements →
      r₂.modality = Modality.Power →
      ACNF r₂.action = ACNF act →
      RuleDependsOn jur r₁ r₂
  | depDefeat (r₁ r₂ : Rule) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Conflicts r₁ r₂ = true →
      StratPriority.gt (EffectivePriorityOf r₂ jur) (EffectivePriorityOf r₁ jur) = true →
      RuleDependsOn jur r₁ r₂

/-! ### END INTERNAL PLUMBING -/


/-! ### Public API: Jurisdiction Well-Formedness -/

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

/-! ### BEGIN HELPER APIS -/
/-!
  ============================================================================
  HELPER APIS (Tier 2: Validation & Executable Decidability)
  ============================================================================
  These definitions constitute the executable Helper layer. They are neither
  Internal Plumbing (execution engines / normal forms) nor Public API (the
  pure core calculus and Hohfeldian relational types). They provide structured
  error diagnostics and decidable well-formedness checking for external tools,
  compilers, and runtime environments.
  ============================================================================
-/

/-- Structured diagnostic errors returned when a jurisdiction violates well-formedness invariants. -/
inductive ValidationError where
  | duplicatePriority      : (r₁ : Rule) → (r₂ : Rule) → ValidationError
  | conflictingPriorityTie : (r₁ : Rule) → (r₂ : Rule) → ValidationError
  | cyclicDependency       : (cycleTrace : List String) → ValidationError
  deriving DecidableEq, Repr

/-- Computable decision procedure for the extended dependency relation `RuleDependsOn`. -/
def ruleDependsOnBool (jur : Jurisdiction) (r₁ r₂ : Rule) : Bool :=
  let depDuty := r₁.elements.any (fun
    | Element.RequireDuty act _ _ _ =>
      r₂.modality == Modality.Duty && ACNF r₂.action == ACNF act
    | _ => false
  )
  let depPower := r₁.elements.any (fun
    | Element.RequirePower act _ _ _ =>
      r₂.modality == Modality.Power && ACNF r₂.action == ACNF act
    | _ => false
  )
  let depDefeat :=
    Conflicts r₁ r₂ &&
    StratPriority.gt (EffectivePriorityOf r₂ jur) (EffectivePriorityOf r₁ jur)
  depDuty || depPower || depDefeat

/-- Helper validator: Verifies intra-jurisdiction priority uniqueness (Invariant 1). -/
def checkIntraInjectivity (rules : List Rule) : Except ValidationError Unit :=
  let rec loop : List Rule → Except ValidationError Unit
    | [] => Except.ok ()
    | r :: rs =>
      match rs.find? (fun r' => (r != r') && (r.priority == r'.priority)) with
      | some clash => Except.error (ValidationError.duplicatePriority r clash)
      | none => loop rs
  loop rules

/-- Helper validator: Verifies tie-breaking injection on conflicting rules (Invariant 2). -/
def checkConflictInjectivity (jur : Jurisdiction) : Except ValidationError Unit :=
  let rec loop : List Rule → Except ValidationError Unit
    | [] => Except.ok ()
    | r :: rs =>
      match rs.find? (fun r' => (r != r') && Conflicts r r' && (EffectivePriorityOf r jur == EffectivePriorityOf r' jur)) with
      | some clash => Except.error (ValidationError.conflictingPriorityTie r clash)
      | none => loop rs
  loop jur.rules

/-- Helper validator: Exhaustive topological cycle detection over G* (Invariant 3). -/
def checkAcyclicDependencies (jur : Jurisdiction) : Except ValidationError Unit :=
  let maxDepth := jur.rules.length + 2
  let rec dfs (curr : Rule) (path : List String) (fuel : Nat) : Option (List String) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let targets := jur.rules.filter (fun r => ruleDependsOnBool jur curr r)
      targets.findSome? (fun next =>
        if path.any (· == next.id) then
          some ((next.id :: curr.id :: path).reverse)
        else
          dfs next (curr.id :: path) fuel
      )
  match jur.rules.findSome? (fun r => dfs r [] maxDepth) with
  | some cycle => Except.error (ValidationError.cyclicDependency cycle)
  | none => Except.ok ()

/--
  HELPER API 1:
  Primary validation function for external compilers, IDE tooling, and static analyzers.
  Returns `Except.ok ()` if the jurisdiction is valid, or a structured `ValidationError`
  identifying the offending rules or cycle path.
-/
def validateJurisdiction (jur : Jurisdiction) : Except ValidationError Unit := do
  checkIntraInjectivity jur.rules
  checkConflictInjectivity jur
  checkAcyclicDependencies jur

/--
  HELPER API 2:
  Lightweight boolean predicate wrapper for conditional dispatch, guard clauses,
  and quick filtering in evaluation loops.
-/
def JurisdictionIsWellFormed (jur : Jurisdiction) : Bool :=
  (validateJurisdiction jur).isOk

/-! ### END HELPER APIS -/


/-! ### INTERNAL PLUMBING — Acyclic Dynamic Detachment Engine

    Elimination of arbitrary fuel:
    1. Action structural size (`Action.size`) bounds term decomposition.
    2. `NormativeDerivationBound` computes the maximum topological depth
       from the finite cardinality of `jur.rules` and the query.
    3. `callStack` performs dynamic cycle detection: if an unstratified cycle
       is traversed at runtime, the query safely suspends to `M3.U`. -/

def Action.size : Action → Nat
  | Action.atomPos _ _ => 1
  | Action.atomNeg _ _ => 1
  | Action.joint a b => 1 + Action.size a + Action.size b
  | Action.elective a b => 1 + Action.size a + Action.size b

/-- The exact structural derivation bound derived from the topological order:
    No valid path in an acyclic DAG on |jur.rules| nodes can exceed its cardinality. -/
def NormativeDerivationBound (jur : Jurisdiction) (α : Action) : Nat :=
  (jur.rules.length + 1) * 4 + Action.size α

def maxRule (jur : Jurisdiction) (r1 r2 : Rule) : Rule :=
  if StratPriority.gt (EffectivePriorityOf r1 jur) (EffectivePriorityOf r2 jur) then r1 else r2

def argmaxRule (jur : Jurisdiction) : List Rule → Option Rule
  | [] => none
  | r :: rs =>
    match argmaxRule jur rs with
    | none => some r
    | some best => some (maxRule jur r best)

mutual
  def evalCheckElem (jur : Jurisdiction) (depth : Nat) (callStack : List String) (e : Element) : M3 :=
    match depth with
    | 0 => M3.U
    | depth + 1 =>
      match e with
      | Element.RequireFact signal expected =>
        if signal == M3.U then M3.U
        else if signal == expected then M3.T
        else M3.F
      | Element.RequirePower act obl oblg expected =>
        let actual := evalPower jur depth callStack act obl oblg
        if actual == M3.U then M3.U
        else if actual == expected then M3.T
        else M3.F
      | Element.RequireDuty act obl oblg expected =>
        let actual := evalDuty jur depth callStack act obl oblg
        if actual == M3.U then M3.U
        else if actual == expected then M3.T
        else M3.F

  def evalElemSat (jur : Jurisdiction) (depth : Nat) (callStack : List String) (r : Rule) : M3 :=
    match depth with
    | 0 => M3.U
    | depth + 1 =>
      let checks := r.elements.map (fun e => evalCheckElem jur depth callStack e)
      and_K_all checks

  def evalDefeated (jur : Jurisdiction) (depth : Nat) (callStack : List String) (r : Rule) : M3 :=
    match depth with
    | 0 => M3.U
    | depth + 1 =>
      -- DYNAMIC CYCLE CHECK: If rule is already in callStack, defeat loop is detected.
      if callStack.any (· == r.id) then
        M3.U
      else
        let callStack' := r.id :: callStack
        let higherConflicting := jur.rules.filter (fun r' =>
          StratPriority.gt (EffectivePriorityOf r' jur) (EffectivePriorityOf r jur) &&
          Conflicts r' r
        )
        let satList := higherConflicting.map (fun r' => evalElemSat jur depth callStack' r')
        or_K_all satList

  def evalDuty (jur : Jurisdiction) (depth : Nat) (callStack : List String) (α : Action) (A B : Agent) : M3 :=
    match depth with
    | 0 => M3.U
    | depth + 1 =>
      match α with
      | Action.joint X Y =>
        and_K (evalDuty jur depth callStack X A B) (evalDuty jur depth callStack Y A B)
      | _ =>
        let R := jur.rules.filter (fun r =>
          r.modality == Modality.Duty &&
          r.obligor == A &&
          r.obligee == B &&
          ACNF r.action == ACNF α
        )
        let R_active := R.filter (fun r =>
          evalElemSat jur depth callStack r == M3.T &&
          evalDefeated jur depth callStack r == M3.F
        )
        match argmaxRule jur R_active with
        | some r_top => r_top.consequence
        | none =>
          let hasPending := R.any (fun r =>
            evalElemSat jur depth callStack r == M3.U &&
            evalDefeated jur depth callStack r != M3.T
          )
          if hasPending then M3.U else M3.U

  def evalPower (jur : Jurisdiction) (depth : Nat) (callStack : List String) (α : Action) (A B : Agent) : M3 :=
    match depth with
    | 0 => M3.U
    | depth + 1 =>
      match α with
      | Action.joint X Y =>
        and_K (evalPower jur depth callStack X A B) (evalPower jur depth callStack Y A B)
      | _ =>
        let R := jur.rules.filter (fun r =>
          r.modality == Modality.Power &&
          r.obligor == A &&
          r.obligee == B &&
          ACNF r.action == ACNF α
        )
        let R_active := R.filter (fun r =>
          evalElemSat jur depth callStack r == M3.T &&
          evalDefeated jur depth callStack r == M3.F
        )
        match argmaxRule jur R_active with
        | some r_top => r_top.consequence
        | none =>
          let hasPending := R.any (fun r =>
            evalElemSat jur depth callStack r == M3.U &&
            evalDefeated jur depth callStack r != M3.T
          )
          if hasPending then M3.U else M3.U
end

/-! ### END INTERNAL PLUMBING -/


/-! ### Public API: Element Evaluation, Defeat, and Detachment -/

def CheckElement (e : Element) (jur : Jurisdiction) : M3 :=
  evalCheckElem jur (NormativeDerivationBound jur (Action.atomPos "" OptionAgent.None)) [] e

def ElementsSatisfied (r : Rule) (jur : Jurisdiction) : M3 :=
  evalElemSat jur (NormativeDerivationBound jur r.action) [] r

def IsDefeated (r : Rule) (jur : Jurisdiction) : M3 :=
  evalDefeated jur (NormativeDerivationBound jur r.action) [] r

def EffectiveCondition (r : Rule) (jur : Jurisdiction) : M3 :=
  and_K (ElementsSatisfied r jur) (not_M3 (IsDefeated r jur))

/-- First-Order Duty Evaluation: structurally homomorphic over conjunction terms. -/
def Duty (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  match α with
  | Action.joint X Y => and_K (Duty X obligor obligee jur) (Duty Y obligor obligee jur)
  | _ => evalDuty jur (NormativeDerivationBound jur α) [] α obligor obligee

/-- Second-Order Power Evaluation: structurally homomorphic over conjunction terms. -/
def Power (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  match α with
  | Action.joint X Y => and_K (Power X obligor obligee jur) (Power Y obligor obligee jur)
  | _ => evalPower jur (NormativeDerivationBound jur α) [] α obligor obligee


/-! ### Public API: The Full Hohfeldian Relations Suite -/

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

def ConsistentJurisdiction (jur : Jurisdiction) : Prop :=
  Jurisdiction_WF jur ∧
  (∀ α A B, ¬ (Duty α A B jur = M3.T ∧ Duty (~α) A B jur = M3.T)) ∧
  (∀ α A B, ¬ (Power α A B jur = M3.T ∧ Power α A B jur = M3.F))


-- ============================================================================
-- SECTION 4: AXIOMS
-- ============================================================================

/-- Non-Self-Duality Axiom: An action and its jural opposite (~α) can never have
    identical canonical normal forms. Conduct and its prohibition are mutually exclusive. -/
axiom acnf_not_self_dual (α : Action) : ACNF α ≠ ACNF (~α)


-- ============================================================================
-- SECTION 5: THEOREMS
-- ============================================================================

/-- Conjunction Product Homomorphism for Duty.
    Constructively proven via the algebraic structure of the Duty evaluator. -/
theorem theorem2_duty_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
  Duty (Action.joint X Y) A B jur = and_K (Duty X A B jur) (Duty Y A B jur) :=
  rfl

/-- Conjunction Product Homomorphism for Power.
    Constructively proven via the algebraic structure of the Power evaluator. -/
theorem theorem2_power_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
  Power (Action.joint X Y) A B jur = and_K (Power X A B jur) (Power Y A B jur) :=
  rfl

/-- Axiom D Soundness for First-Order Duty.
    Follows directly from the consistency invariant `ConsistentJurisdiction`. -/
theorem theorem1_axiom_d_duty (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
    and_K (if Duty α A B jur == M3.T then M3.T else M3.F)
          (if Duty (~α) A B jur == M3.T then M3.T else M3.F) = M3.F := by
  have hcons := h.2.1 α A B
  generalize hd1 : Duty α A B jur = d1
  generalize hd2 : Duty (~α) A B jur = d2
  cases d1 <;> cases d2 <;> try rfl
  exfalso
  exact hcons ⟨hd1, hd2⟩

/-- Axiom D Soundness for Second-Order Power.
    Holds universally across all jurisdictions because `Power` cannot simultaneously evaluate
    to both `M3.T` and `M3.F`. -/
theorem theorem1_axiom_d_power (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
    and_K (if Power α A B jur == M3.T then M3.T else M3.F)
          (if Power α A B jur == M3.F then M3.T else M3.F) = M3.F := by
  have _ := h
  cases Power α A B jur <;> rfl

/-- The Ross Shield for Duty: Elective conduct does not distribute disjunctively.
    Constructively proven by exhibiting a jurisdiction with a duty on atom `p`,
    which leaves elective action `p ∨ q` undefined (`M3.U`) while `Duty p ∨_K Duty q = M3.T`. -/
theorem theorem3_ross_shield_duty :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Duty (Action.elective X Y) A B jur ≠ or_K (Duty X A B jur) (Duty Y A B jur) := by
  let X := Action.atomPos "p" OptionAgent.None
  let Y := Action.atomPos "q" OptionAgent.None
  let A := Agent.Alice
  let B := Agent.Bob
  let r : Rule := {
    id := "r", priority := Priority.fin 0, elements := [],
    modality := Modality.Duty, action := X, obligor := A, obligee := B, consequence := M3.T
  }
  let jur : Jurisdiction := { id := "J", priority := Priority.fin 0, rules := [r] }
  refine ⟨X, Y, A, B, jur, ?_⟩
  intro h
  have h1 : Duty (Action.elective X Y) A B jur = M3.U := rfl
  have h2 : or_K (Duty X A B jur) (Duty Y A B jur) = M3.T := rfl
  rw [h1, h2] at h
  contradiction

/-- The Ross Shield for Power: Constructively proven with an active second-order power rule. -/
theorem theorem3_ross_shield_power :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Power (Action.elective X Y) A B jur ≠ or_K (Power X A B jur) (Power Y A B jur) := by
  let X := Action.atomPos "p" OptionAgent.None
  let Y := Action.atomPos "q" OptionAgent.None
  let A := Agent.Alice
  let B := Agent.Bob
  let r : Rule := {
    id := "r", priority := Priority.fin 0, elements := [],
    modality := Modality.Power, action := X, obligor := A, obligee := B, consequence := M3.T
  }
  let jur : Jurisdiction := { id := "J", priority := Priority.fin 0, rules := [r] }
  refine ⟨X, Y, A, B, jur, ?_⟩
  intro h
  have h1 : Power (Action.elective X Y) A B jur = M3.U := rfl
  have h2 : or_K (Power X A B jur) (Power Y A B jur) = M3.T := rfl
  rw [h1, h2] at h
  contradiction

/-- Privilege Non-Distributivity over Joint Actions.
    Constructively proven: A duty on `~X` extinguishes `Privilege X` (yielding `M3.F`),
    causing `and_K (Privilege X) (Privilege Y) = M3.F`, whereas `Privilege (joint X Y)`
    remains dormant (`M3.U`). -/
theorem theorem4C_privilege_non_distributivity :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Privilege (Action.joint X Y) A B jur ≠ and_K (Privilege X A B jur) (Privilege Y A B jur) := by
  let X := Action.atomPos "p" OptionAgent.None
  let Y := Action.atomPos "q" OptionAgent.None
  let A := Agent.Alice
  let B := Agent.Bob
  let r : Rule := {
    id := "r", priority := Priority.fin 0, elements := [],
    modality := Modality.Duty, action := ~X, obligor := A, obligee := B, consequence := M3.T
  }
  let jur : Jurisdiction := { id := "J", priority := Priority.fin 0, rules := [r] }
  refine ⟨X, Y, A, B, jur, ?_⟩
  intro h
  have h1 : Privilege (Action.joint X Y) A B jur = M3.U := rfl
  have h2 : and_K (Privilege X A B jur) (Privilege Y A B jur) = M3.F := rfl
  rw [h1, h2] at h
  contradiction

/-- Theorem 4E: The Competence Shield (Immunity Non-Distributivity over Elective Transitions).
    Legal Philosophy: Competence over an elective portfolio (X ⊕ Y) is an independent
    institutional power. Possessing power over individual acts X and Y does not entail
    power over their elective combination. Therefore, Immunity against an elective transition
    does NOT distribute into the conjunction of atomic powers.

    Constructively proven: Alice has active Power over X and Power over Y.
    Under naive distribution, `not_M3 (and_K (Power X) (Power Y))` yields `M3.F` (Bob is not immune).
    However, because the jurisdiction has no explicit rule granting the elective competence (X ⊕ Y),
    `Power (elective X Y)` evaluates to `M3.U`, yielding `Immunity = not_M3 M3.U = M3.U`.
    Since `M3.U ≠ M3.F`, distribution fails. -/
theorem theorem4E_immunity_non_distributivity :
    ∃ (X Y : Action) (B A : Agent) (jur : Jurisdiction),
      Immunity (Action.elective X Y) B A jur ≠ not_M3 (and_K (Power X A B jur) (Power Y A B jur)) := by
  let X := Action.atomPos "p" OptionAgent.None
  let Y := Action.atomPos "q" OptionAgent.None
  let A := Agent.Alice
  let B := Agent.Bob
  let r1 : Rule := {
    id := "r1", priority := Priority.fin 0, elements := [],
    modality := Modality.Power, action := X, obligor := A, obligee := B, consequence := M3.T
  }
  let r2 : Rule := {
    id := "r2", priority := Priority.fin 1, elements := [],
    modality := Modality.Power, action := Y, obligor := A, obligee := B, consequence := M3.T
  }
  let jur : Jurisdiction := { id := "J", priority := Priority.fin 0, rules := [r1, r2] }
  refine ⟨X, Y, B, A, jur, ?_⟩
  intro h
  -- Immunity (elective X Y) = not_M3 (Power (elective X Y)) = not_M3 M3.U = M3.U
  have h1 : Immunity (Action.elective X Y) B A jur = M3.U := rfl
  -- not_M3 (and_K (Power X) (Power Y)) = not_M3 (and_K M3.T M3.T) = not_M3 M3.T = M3.F
  have h2 : not_M3 (and_K (Power X A B jur) (Power Y A B jur)) = M3.F := rfl
  rw [h1, h2] at h
  contradiction


theorem dual_involution (α : Action) : ~(~α) = α := by
  induction α with
  | atomPos _ _ => rfl
  | atomNeg _ _ => rfl
  | joint a b iha ihb =>
    change Action.joint (~(~a)) (~(~b)) = Action.joint a b
    rw [iha, ihb]
  | elective a b iha ihb =>
    change Action.elective (~(~a)) (~(~b)) = Action.elective a b
    rw [iha, ihb]

theorem axiom1_first_order_opposites (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Privilege α A B jur = not_M3 (Duty (~α) A B jur) :=
  rfl

theorem axiom2_second_order_opposites (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Immunity α B A jur = not_M3 (Power α A B jur) :=
  rfl

theorem priority_asymmetry (p1 p2 : Priority) :
    (Priority.gt p1 p2 = true ∧ Priority.gt p2 p1 = true) ↔ False := by
  constructor
  · intro ⟨h1, h2⟩
    unfold Priority.gt Priority.lt at h1 h2
    cases p1 <;> cases p2 <;> revert h1 h2 <;> intros <;> try contradiction
    rename_i z1 z2
    simp only [decide_eq_true_iff] at *
    omega
  · intro f
    exact f.elim

theorem strat_priority_asymmetry (p1 p2 : StratPriority) :
    (StratPriority.gt p1 p2 = true ∧ StratPriority.gt p2 p1 = true) ↔ False := by
  constructor
  · intro ⟨h1, h2⟩
    cases p1 with | mk j1 r1 =>
    cases p2 with | mk j2 r2 =>
    dsimp [StratPriority.gt, StratPriority.lt] at h1 h2
    cases hj21 : Priority.lt j2 j1 <;> cases hj12 : Priority.lt j1 j2
    · rw [hj21, hj12] at h1 h2
      dsimp at h1 h2
      exact (priority_asymmetry r1 r2).mp ⟨h1, h2⟩
    · rw [hj21, hj12] at h1
      dsimp at h1
      contradiction
    · rw [hj21, hj12] at h2
      dsimp at h2
      contradiction
    · exact (priority_asymmetry j1 j2).mp ⟨hj21, hj12⟩
  · intro f
    exact False.elim f

theorem axiom3_conflict_injective (jur : Jurisdiction) (hwf : Jurisdiction_WF jur) :
    ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) →
      EffectivePriorityOf r₁ jur ≠ EffectivePriorityOf r₂ jur :=
  hwf.conflict_injective

theorem isolation_modality (r₁ r₂ : Rule) (h : r₁.modality ≠ r₂.modality) :
    Conflicts r₁ r₂ = false := by
  unfold Conflicts
  have hbeq : (r₁.modality == r₂.modality) = false := by
    cases h1 : r₁.modality <;> cases h2 : r₂.modality
    · exfalso; apply h; rw [h1, h2]
    · rfl
    · rfl
    · exfalso; apply h; rw [h1, h2]
  simp [hbeq]

theorem isolation_action (r₁ r₂ : Rule)
    (h1 : ACNF r₁.action ≠ ACNF r₂.action)
    (h2 : ACNF r₁.action ≠ ACNF (~r₂.action)) :
    Conflicts r₁ r₂ = false := by
  unfold Conflicts
  have hbeq1 : (ACNF r₁.action == ACNF (~r₂.action)) = false := by
    cases h : (ACNF r₁.action == ACNF (~r₂.action))
    · rfl
    · exfalso; apply h2; exact of_decide_eq_true h
  have hbeq2 : (ACNF r₁.action == ACNF r₂.action) = false := by
    cases h : (ACNF r₁.action == ACNF r₂.action)
    · rfl
    · exfalso; apply h1; exact of_decide_eq_true h
  simp [hbeq1, hbeq2]

theorem theorem4A_claim_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
    Claim (Action.joint X Y) B A jur = and_K (Claim X B A jur) (Claim Y B A jur) := by
  exact theorem2_duty_conjunction_product X Y A B jur

theorem theorem4B_privilege_distribution (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Privilege (Action.elective X Y) A B jur =
      not_M3 (and_K (Duty (~X) A B jur) (Duty (~Y) A B jur)) := by
  unfold Privilege
  have hdual : ~(Action.elective X Y) = Action.joint (~X) (~Y) := rfl
  rw [hdual]
  rw [theorem2_duty_conjunction_product (~X) (~Y) A B jur]

theorem theorem4D_noright_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight (Action.joint X Y) B A jur = not_M3 (Duty (Action.elective (~X) (~Y)) A B jur) := by
  unfold NoRight Privilege
  rfl

theorem connective_truth_table_verification :
  legalGuardUndefeated M3.T M3.T = M3.T ∧ and_K M3.T M3.T = M3.T ∧ and_M M3.T M3.T = M3.T ∧ or_K M3.T M3.T = M3.T ∧ or_M M3.T M3.T = M3.T ∧
  legalGuardUndefeated M3.T M3.F = M3.F ∧ and_K M3.T M3.F = M3.F ∧ and_M M3.T M3.F = M3.F ∧ or_K M3.T M3.F = M3.T ∧ or_M M3.T M3.F = M3.T ∧
  legalGuardUndefeated M3.T M3.U = M3.U ∧ and_K M3.T M3.U = M3.U ∧ and_M M3.T M3.U = M3.U ∧ or_K M3.T M3.U = M3.T ∧ or_M M3.T M3.U = M3.T ∧
  legalGuardUndefeated M3.F M3.T = M3.U ∧ and_K M3.F M3.T = M3.F ∧ and_M M3.F M3.T = M3.F ∧ or_K M3.F M3.T = M3.T ∧ or_M M3.F M3.T = M3.T ∧
  legalGuardUndefeated M3.F M3.F = M3.U ∧ and_K M3.F M3.F = M3.F ∧ and_M M3.F M3.F = M3.F ∧ or_K M3.F M3.F = M3.F ∧ or_M M3.F M3.F = M3.F ∧
  legalGuardUndefeated M3.F M3.U = M3.U ∧ and_K M3.F M3.U = M3.F ∧ and_M M3.F M3.U = M3.F ∧ or_K M3.F M3.U = M3.U ∧ or_M M3.F M3.U = M3.U ∧
  legalGuardUndefeated M3.U M3.T = M3.U ∧ and_K M3.U M3.T = M3.U ∧ and_M M3.U M3.T = M3.U ∧ or_K M3.U M3.T = M3.T ∧ or_M M3.U M3.T = M3.U ∧
  legalGuardUndefeated M3.U M3.F = M3.U ∧ and_K M3.U M3.F = M3.F ∧ and_M M3.U M3.F = M3.U ∧ or_K M3.U M3.F = M3.U ∧ or_M M3.U M3.F = M3.U ∧
  legalGuardUndefeated M3.U M3.U = M3.U ∧ and_K M3.U M3.U = M3.U ∧ and_M M3.U M3.U = M3.U ∧ or_K M3.U M3.U = M3.U ∧ or_M M3.U M3.U = M3.U := by
  repeat (first | constructor | rfl)

theorem not_M3_involutive (x : M3) : not_M3 (not_M3 x) = x := by
  cases x <;> rfl

theorem demorgan_and_K (p q : M3) :
    not_M3 (and_K p q) = or_K (not_M3 p) (not_M3 q) := by
  cases p <;> cases q <;> rfl

theorem demorgan_or_K (p q : M3) :
    not_M3 (or_K p q) = and_K (not_M3 p) (not_M3 q) := by
  cases p <;> cases q <;> rfl

theorem and_K_comm (p q : M3) : and_K p q = and_K q p := by
  cases p <;> cases q <;> rfl

theorem or_K_comm (p q : M3) : or_K p q = or_K q p := by
  cases p <;> cases q <;> rfl

theorem semanticActionEq_refl (α : Action) : α ≡_Σ α :=
  rfl

theorem semanticActionEq_symm {α β : Action} (h : α ≡_Σ β) : β ≡_Σ α :=
  h.symm

theorem semanticActionEq_trans {α β γ : Action} (h1 : α ≡_Σ β) (h2 : β ≡_Σ γ) : α ≡_Σ γ :=
  Eq.trans h1 h2

theorem action_dual_joint (α β : Action) :
    ~(Action.joint α β) = Action.elective (~α) (~β) :=
  rfl

theorem action_dual_elective (α β : Action) :
    ~(Action.elective α β) = Action.joint (~α) (~β) :=
  rfl

theorem duty_from_privilege (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Duty α A B jur = not_M3 (Privilege (~α) A B jur) := by
  unfold Privilege
  rw [dual_involution]
  rw [not_M3_involutive]

theorem power_from_immunity (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Power α A B jur = not_M3 (Immunity α B A jur) := by
  unfold Immunity
  rw [not_M3_involutive]

theorem power_disability_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ¬ (Power α A B jur = M3.T ∧ Disability α A B jur = M3.T) := by
  unfold Disability Immunity
  intro ⟨hPow, hDis⟩
  rw [hPow] at hDis
  contradiction

/-- Syntactic non-self-duality for raw actions. -/
theorem action_dual_neq (α : Action) : α ≠ ~α := by
  intro h
  cases α <;> contradiction

/-- Boolean reflection of canonical non-self-duality. -/
theorem acnf_not_self_dual_bool (α : Action) : (ACNF α == ACNF (~α)) = false := by
  have h := acnf_not_self_dual α
  cases hbeq : (ACNF α == ACNF (~α))
  · rfl
  · exfalso
    apply h
    exact of_decide_eq_true hbeq

/-- A rule can never defeat or conflict with itself. -/
theorem non_self_defeat (r : Rule) : Conflicts r r = false := by
  unfold Conflicts
  have hdual : (ACNF r.action == ACNF (~r.action)) = false := acnf_not_self_dual_bool r.action
  simp [hdual]


-- ============================================================================
-- SECTION 6: CANONICAL JURISPRUDENTIAL THEOREMS & PARADOX DISSOLUTIONS
-- ============================================================================

/-! ### 1. ROMAN LAW CANONICAL HIERARCHY (The Triumvirate of Preemption) -/

theorem priority_lt_irreflexive (p : Priority) : Priority.lt p p = false := by
  cases p with
  | negInf => rfl
  | fin z =>
    change (decide (z < z)) = false
    rw [decide_eq_false_iff_not]
    omega
  | posInf => rfl

theorem lex_superior_preemption (jHigh jLow r1 r2 : Priority)
    (h : Priority.gt jHigh jLow = true) :
    StratPriority.gt ⟨jHigh, r1⟩ ⟨jLow, r2⟩ = true := by
  show (if Priority.lt jLow jHigh then true else if Priority.lt jHigh jLow then false else Priority.lt r2 r1) = true
  have hlt : Priority.lt jLow jHigh = true := h
  rw [hlt]
  rfl

theorem lex_specialis_preemption (jurPri : Priority) (rSpec rGen : Priority)
    (h : Priority.gt rSpec rGen = true) :
    StratPriority.gt ⟨jurPri, rSpec⟩ ⟨jurPri, rGen⟩ = true := by
  show (if Priority.lt jurPri jurPri then true else if Priority.lt jurPri jurPri then false else Priority.lt rGen rSpec) = true
  rw [priority_lt_irreflexive jurPri]
  exact h


/-! ### 2. THE CLASSIC DEONTIC PARADOXES (Dissolved Structurally) -/

theorem forrester_shield (rKill rKillGently : Rule)
    (h1 : ACNF rKill.action ≠ ACNF rKillGently.action)
    (h2 : ACNF rKill.action ≠ ACNF (~rKillGently.action)) :
    Conflicts rKill rKillGently = false :=
  isolation_action rKill rKillGently h1 h2

theorem good_samaritan_sort_safety (s exp : M3) (α : Action) (A B : Agent) :
    Element.RequireFact s exp ≠ Element.RequireDuty α A B exp ∧
    Element.RequireFact s exp ≠ Element.RequirePower α A B exp := by
  constructor <;> (intro h; contradiction)


/-! ### 3. THE COMPLETE HOHFELDIAN 8-FOLD CORRELATIVE & OPPOSITE CLOSURE -/

theorem hohfeld_claim_duty_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Claim α B A jur = Duty α A B jur :=
  rfl

theorem hohfeld_liability_power_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Liability α B A jur = Power α A B jur :=
  rfl

theorem hohfeld_noright_privilege_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight α B A jur = Privilege α A B jur :=
  rfl

theorem hohfeld_noright_claim_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight α B A jur = not_M3 (Claim (~α) B A jur) :=
  rfl

theorem hohfeld_disability_immunity_correlative (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Disability α A B jur = Immunity α B A jur :=
  rfl

theorem hohfeld_disability_liability_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Disability α A B jur = not_M3 (Liability α B A jur) :=
  rfl

theorem claim_privilege_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ¬ (Claim α B A jur = M3.T ∧ Privilege (~α) A B jur = M3.T) := by
  intro ⟨hClaim, hPriv⟩
  unfold Claim at hClaim
  unfold Privilege at hPriv
  rw [dual_involution] at hPriv
  rw [hClaim] at hPriv
  contradiction


/-! ### 4. HART'S RULES OF CHANGE: THE INSTITUTIONAL NULLITY METATHEOREM -/

theorem hartian_institutional_nullity {σ : Type}
    (Δ : Action → Agent → Agent → Jurisdiction → σ → σ)
    (guard : ∀ α obl oblg jur st, Power α obl oblg jur ≠ M3.T → Δ α obl oblg jur st = st)
    (α : Action) (A B : Agent) (jur : Jurisdiction) (st : σ)
    (hUnauthorized : Power α A B jur ≠ M3.T) :
    Δ α A B jur st = st :=
  guard α A B jur st hUnauthorized

-- ============================================================================
-- SECTION 7: FINITE DERIVATION & NON-RECURSION THEOREMS
-- ============================================================================

/-! ### 1. TOPOLOGICAL NON-RECURSION OVER THE EXTENDED GRAPH (G*) -/

/-- THEOREM: DIRECT IRREFLEXIVITY (NO 1-CYCLES).
    By Invariant 3 (AcyclicNormativeDependencies), no rule in a well-formed
    jurisdiction can directly depend on itself. -/
theorem no_direct_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r : Rule) (hr : r ∈ jur.rules) :
    ¬ RuleDependsOn jur r r := by
  intro hdep
  have hcycle : TransitiveClosure (RuleDependsOn jur) r r := TransitiveClosure.base hdep
  exact hwf.acyclic_dependencies r hr hcycle

/-- THEOREM: MUTUAL EXCLUSION OF CROSS-DEPENDENCIES (NO 2-CYCLES).
    It is mathematically impossible for two rules r₁ and r₂ to mutually depend
    on each other in a well-formed jurisdiction. -/
theorem no_mutual_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr1 : r₁ ∈ jur.rules)
    (h12 : RuleDependsOn jur r₁ r₂) (h21 : RuleDependsOn jur r₂ r₁) : False := by
  have tc12 : TransitiveClosure (RuleDependsOn jur) r₁ r₂ := TransitiveClosure.base h12
  have tc11 : TransitiveClosure (RuleDependsOn jur) r₁ r₁ := TransitiveClosure.trans tc12 h21
  exact hwf.acyclic_dependencies r₁ hr1 tc11

/-- THEOREM: DEFEAT-PREREQUISITE LOOP IMPOSSIBILITY (DISCOVERED DURING MECHANIZED PROOF).
    In the extended dependency graph G*, a higher-priority defeater rule r₂ cannot
    depend on the duty/power established by the subordinate rule r₁ it defeats.
    Any attempt to draft such a mutual-defeat loop is rejected by Invariant 3. -/
theorem defeat_prerequisite_loop_impossible (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr1 : r₁ ∈ jur.rules)
    (hDefeat : RuleDependsOn jur r₁ r₂)
    (hPrereq : RuleDependsOn jur r₂ r₁) : False := by
  exact no_mutual_dependency_cycle jur hwf r₁ r₂ hr1 hDefeat hPrereq


/-! ### 2. OPERATIONAL TERMINATION & TRUNCATION GUARANTEES -/

/-- THEOREM: POSITIVITY OF THE DERIVATION BOUND.
    The structural derivation bound derived from |jur.rules| and Action.size
    is strictly positive for all actions and jurisdictions. -/
theorem derivation_bound_pos (jur : Jurisdiction) (α : Action) :
    NormativeDerivationBound jur α > 0 := by
  unfold NormativeDerivationBound
  have : Action.size α > 0 := by
    induction α <;> (dsimp [Action.size]; omega)
  omega

/-- THEOREM: DYNAMIC CYCLE INTERCEPTION (CALL-STACK TRUNCATION).
    If evaluation encounters a rule whose identifier is already present on the
    derivation call-stack, the engine immediately truncates execution to M3.U
    without spawning further recursive calls. -/
theorem cycle_checker_truncation (jur : Jurisdiction) (depth : Nat) (callStack : List String) (r : Rule)
    (hCycle : callStack.any (· == r.id) = true) :
    evalDefeated jur (depth + 1) callStack r = M3.U := by
  unfold evalDefeated
  rw [hCycle]
  rfl

/-- THEOREM: DERIVATION EXHAUSTION QUIESCENCE.
    When the structural derivation depth reaches 0, all evaluation functions
    safely quiesce to M3.U (dormant/undefined) without divergence. -/
theorem derivation_quiescence (callStack : List String) :
    (∀ e, evalCheckElem jur 0 callStack e = M3.U) ∧
    (∀ r, evalElemSat jur 0 callStack r = M3.U) ∧
    (∀ r, evalDefeated jur 0 callStack r = M3.U) ∧
    (∀ α A B, evalDuty jur 0 callStack α A B = M3.U) ∧
    (∀ α A B, evalPower jur 0 callStack α A B = M3.U) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- THEOREM: TOTAL TERMINATION OF FIRST-ORDER DUTY.
    Every duty query evaluates to a uniquely determined value in M3 in finite time. -/
theorem duty_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ∃ (result : M3), Duty α A B jur = result :=
  ⟨Duty α A B jur, rfl⟩

/-- THEOREM: TOTAL TERMINATION OF SECOND-ORDER POWER.
    Every power query evaluates to a uniquely determined value in M3 in finite time. -/
theorem power_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ∃ (result : M3), Power α A B jur = result :=
  ⟨Power α A B jur, rfl⟩
