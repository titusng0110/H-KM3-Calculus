/-
  ============================================================================
  THE H-KM3 Calculus RELATIONAL TYPE SYSTEM
  Formal Specification in Vanilla Lean 4 (No Mathlib Required)

  Architecture:
    1. INDUCTIVES (Public API)
    2. STRUCTURES (Public API)
    3. DEFINITIONS
       - Public API (Ontology, Connectives, Hohfeldian Relations, Detachment)
       - Internal Plumbing (Normalization rewriting, fuel bounds, graph DFS)
       - Helper APIs (Tier 2: Static validation diagnostics & decidability)
    4. CANONICAL NORMAL FORM METATHEOREMS (Axiom-Free Duality Foundation)
    5. THEOREMS & CANONICAL METATHEOREMS
       - Group 0: Core Algebraic, Action, & Preemption Lemmas
       - Group 1: Conjunction Product Homomorphisms
       - Group 2: Complete Hohfeldian Structural Identities (Correlatives & Opposites)
       - Group 3: Axiom D Soundness & Jural Incompatibility
       - Group 4: Conflict Scoping, Isolation & Non-Self-Defeat
       - Group 5: Deontic Paradox Dissolution (Ross & Competence Shields)
       - Group 6: Compositional Jural Distributions
       - Group 7: Institutional Nullity & Operational Termination
       - Group 8: Structural Well-Formedness Corollaries
       - Group 9: Truth Table & Connective Verifications
  ============================================================================
-/


-- ============================================================================
-- SECTION 1: INDUCTIVES (PUBLIC API)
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
  | RequireAction : (action : Action) → (signal : M3) → (expected : M3) → Element
  | RequireDuty  : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  | RequirePower : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : M3) → Element
  deriving DecidableEq, Repr


-- ============================================================================
-- SECTION 2: STRUCTURES (PUBLIC API)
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
-- SECTION 3: DEFINITIONS
-- ============================================================================

/-! ### 3.1 PUBLIC API: PROJECTIONS & PREEMPTION -/

def RulesOf (jur : Jurisdiction) : List Rule := jur.rules
def JurisdictionPriorityOf (jur : Jurisdiction) : Priority := jur.priority


/-! ### 3.2 INTERNAL PLUMBING: PRIORITY ORDERING & TIE-BREAKING -/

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

/-- PUBLIC API: Strict preemption order (Lex Superior over Lex Specialis).
    Takes 4 parameters to evaluate preemption between rules across or within jurisdictions. -/
def HasPrecedenceOver (r₁ r₂ : Rule) (j₁ : Jurisdiction) (j₂ : Jurisdiction := j₁) : Bool :=
  StratPriority.gt (EffectivePriorityOf r₁ j₁) (EffectivePriorityOf r₂ j₂)


/-! ### 3.3 PUBLIC API: ACTION ALGEBRA & JURAL DUAL -/

def negate : Action → Action
  | Action.atomPos name actor  => Action.atomNeg name actor
  | Action.atomNeg name actor  => Action.atomPos name actor
  | Action.joint α β           => Action.elective (negate α) (negate β)
  | Action.elective α β        => Action.joint (negate α) (negate β)


/-! ### 3.4 INTERNAL PLUMBING: STRUCTURAL ORDERING & NORMALIZATION -/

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

/-- Internal canonical term rewriting normalizer. -/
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


/-! ### 3.5 PUBLIC API: ACTION EQUIVALENCE -/

def SemanticActionEq (α β : Action) : Bool :=
  ACNF α == ACNF β

infix:50 " ≡_Σ " => SemanticActionEq


/-! ### 3.6 PUBLIC API: THREE-VALUED LOGIC & KLEENE CONNECTIVES -/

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


/-! ### 3.7 PUBLIC API: RULE CONFLICT DETECTION -/

def Conflicts (r₁ r₂ : Rule) : Bool :=
  (r₁.modality == r₂.modality) &&
  (r₁.obligor == r₂.obligor) &&
  (r₁.obligee == r₂.obligee) &&
  ((r₁.action ≡_Σ negate r₂.action) ||
   ((r₁.action ≡_Σ r₂.action) && r₁.consequence != r₂.consequence))


/-! ### 3.8 INTERNAL PLUMBING: EXTENDED DEPENDENCY GRAPH (G*) -/

inductive TransitiveClosure {α : Type} (R : α → α → Prop) : α → α → Prop where
  | base  {x y : α}   : R x y → TransitiveClosure R x y
  | trans {x y z : α} : TransitiveClosure R x y → R y z → TransitiveClosure R x z

inductive RuleDependsOn (jur : Jurisdiction) : Rule → Rule → Prop where
  | depDuty (r₁ r₂ : Rule) (act : Action) (obl oblg : Agent) (exp : M3) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Element.RequireDuty act obl oblg exp ∈ r₁.elements →
      r₂.modality = Modality.Duty →
      (r₂.action ≡_Σ act) = true →
      RuleDependsOn jur r₁ r₂
  | depPower (r₁ r₂ : Rule) (act : Action) (obl oblg : Agent) (exp : M3) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Element.RequirePower act obl oblg exp ∈ r₁.elements →
      r₂.modality = Modality.Power →
      (r₂.action ≡_Σ act) = true →
      RuleDependsOn jur r₁ r₂
  | depDefeat (r₁ r₂ : Rule) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Conflicts r₁ r₂ = true →
      HasPrecedenceOver r₂ r₁ jur jur = true →
      RuleDependsOn jur r₁ r₂


/-! ### 3.9 PUBLIC API: JURISDICTION WELL-FORMEDNESS -/

def XorProp (P Q : Prop) : Prop := (P ∧ ¬ Q) ∨ (¬ P ∧ Q)

infix:30 " ⊻ " => XorProp

def IntraJurisdictionRuleInjectivity (jur : Jurisdiction) : Prop :=
  ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules → r₁ ≠ r₂ → r₁.priority ≠ r₂.priority

def ConflictScopedGlobalInjectivity (jur : Jurisdiction) : Prop :=
  ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules →
    (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) →
    (HasPrecedenceOver r₁ r₂ jur jur = true ⊻ HasPrecedenceOver r₂ r₁ jur jur = true)

def AcyclicNormativeDependencies (jur : Jurisdiction) : Prop :=
  ∀ r, r ∈ jur.rules → ¬ TransitiveClosure (RuleDependsOn jur) r r

structure Jurisdiction_WF (jur : Jurisdiction) : Prop where
  intra_injective      : IntraJurisdictionRuleInjectivity jur
  conflict_injective   : ConflictScopedGlobalInjectivity jur
  acyclic_dependencies : AcyclicNormativeDependencies jur


/-! ### 3.10 HELPER APIS (TIER 2: VALIDATION & DECIDABILITY) -/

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
      r₂.modality == Modality.Duty && (r₂.action ≡_Σ act)
    | _ => false
  )
  let depPower := r₁.elements.any (fun
    | Element.RequirePower act _ _ _ =>
      r₂.modality == Modality.Power && (r₂.action ≡_Σ act)
    | _ => false
  )
  let depDefeat :=
    Conflicts r₁ r₂ && HasPrecedenceOver r₂ r₁ jur jur
  depDuty || depPower || depDefeat

def checkIntraInjectivity (rules : List Rule) : Except ValidationError Unit :=
  let rec loop : List Rule → Except ValidationError Unit
    | [] => Except.ok ()
    | r :: rs =>
      match rs.find? (fun r' => (r != r') && (r.priority == r'.priority)) with
      | some clash => Except.error (ValidationError.duplicatePriority r clash)
      | none => loop rs
  loop rules

def checkConflictInjectivity (jur : Jurisdiction) : Except ValidationError Unit :=
  let rec loop : List Rule → Except ValidationError Unit
    | [] => Except.ok ()
    | r :: rs =>
      match rs.find? (fun r' => (r != r') && Conflicts r r' && (!HasPrecedenceOver r r' jur jur && !HasPrecedenceOver r' r jur jur)) with
      | some clash => Except.error (ValidationError.conflictingPriorityTie r clash)
      | none => loop rs
  loop jur.rules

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

/-- Primary static validation function for external compilers and tooling. -/
def validateJurisdiction (jur : Jurisdiction) : Except ValidationError Unit := do
  checkIntraInjectivity jur.rules
  checkConflictInjectivity jur
  checkAcyclicDependencies jur

/-- Decidable boolean predicate wrapper for fast runtime checks. -/
def JurisdictionIsWellFormed (jur : Jurisdiction) : Bool :=
  (validateJurisdiction jur).isOk


/-! ### 3.11 INTERNAL PLUMBING: ACYCLIC DYNAMIC DETACHMENT ENGINE -/

def Action.size : Action → Nat
  | Action.atomPos _ _ => 1
  | Action.atomNeg _ _ => 1
  | Action.joint a b => 1 + Action.size a + Action.size b
  | Action.elective a b => 1 + Action.size a + Action.size b

def NormativeDerivationBound (jur : Jurisdiction) (α : Action) : Nat :=
  (jur.rules.length + 1) * 4 + Action.size α

theorem derivation_bound_pos (jur : Jurisdiction) (α : Action) :
    NormativeDerivationBound jur α > 0 := by
  unfold NormativeDerivationBound
  have : Action.size α > 0 := by
    induction α <;> (dsimp [Action.size]; omega)
  omega

def maxRule (jur : Jurisdiction) (r1 r2 : Rule) : Rule :=
  if HasPrecedenceOver r1 r2 jur jur then r1 else r2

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
      | Element.RequireAction _act signal expected =>
        if signal == expected then M3.T
        else if signal == M3.U then M3.U
        else M3.F
      | Element.RequireDuty act obl oblg expected =>
        let actual := evalDuty jur depth callStack act obl oblg
        if actual == expected then M3.T
        else if actual == M3.U then M3.U
        else M3.F
      | Element.RequirePower act obl oblg expected =>
        let actual := evalPower jur depth callStack act obl oblg
        if actual == expected then M3.T
        else if actual == M3.U then M3.U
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
      if callStack.any (· == r.id) then
        M3.U
      else
        let callStack' := r.id :: callStack
        let higherConflicting := jur.rules.filter (fun r' =>
          HasPrecedenceOver r' r jur jur && Conflicts r' r
        )
        -- REINSTATEMENT FIX: A defeater only has defeating efficacy if it is undefeated!
        let satList := higherConflicting.map (fun r' =>
          and_K (evalElemSat jur depth callStack' r')
                (not_M3 (evalDefeated jur depth callStack' r'))
        )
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
          (r.action ≡_Σ α)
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
          (r.action ≡_Σ α)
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

theorem cycle_checker_truncation (jur : Jurisdiction) (depth : Nat) (callStack : List String) (r : Rule)
    (hCycle : callStack.any (· == r.id) = true) :
    evalDefeated jur (depth + 1) callStack r = M3.U := by
  unfold evalDefeated
  rw [hCycle]
  rfl

theorem derivation_quiescence (callStack : List String) :
    (∀ e, evalCheckElem jur 0 callStack e = M3.U) ∧
    (∀ r, evalElemSat jur 0 callStack r = M3.U) ∧
    (∀ r, evalDefeated jur 0 callStack r = M3.U) ∧
    (∀ α A B, evalDuty jur 0 callStack α A B = M3.U) ∧
    (∀ α A B, evalPower jur 0 callStack α A B = M3.U) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩


/-! ### 3.12 PUBLIC API: ELEMENT EVALUATION & DETACHMENT -/

def CheckElement (e : Element) (jur : Jurisdiction) : M3 :=
  evalCheckElem jur (NormativeDerivationBound jur (Action.atomPos "" OptionAgent.None)) [] e

def ElementsSatisfied (r : Rule) (jur : Jurisdiction) : M3 :=
  evalElemSat jur (NormativeDerivationBound jur r.action) [] r

def IsDefeated (r : Rule) (jur : Jurisdiction) : M3 :=
  evalDefeated jur (NormativeDerivationBound jur r.action) [] r

def EffectiveCondition (r : Rule) (jur : Jurisdiction) : M3 :=
  and_K (ElementsSatisfied r jur) (not_M3 (IsDefeated r jur))

def Duty (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  match α with
  | Action.joint X Y => and_K (Duty X obligor obligee jur) (Duty Y obligor obligee jur)
  | _ => evalDuty jur (NormativeDerivationBound jur α) [] α obligor obligee

def Power (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  match α with
  | Action.joint X Y => and_K (Power X obligor obligee jur) (Power Y obligor obligee jur)
  | _ => evalPower jur (NormativeDerivationBound jur α) [] α obligor obligee


/-! ### 3.13 PUBLIC API: THE COMPLETE HOHFELDIAN RELATIONS SUITE -/

def Claim (α : Action) (obligee : Agent) (obligor : Agent) (jur : Jurisdiction) : M3 :=
  Duty α obligor obligee jur

def Privilege (α : Action) (obligor : Agent) (obligee : Agent) (jur : Jurisdiction) : M3 :=
  not_M3 (Duty (negate α) obligor obligee jur)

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
  (∀ α A B, ¬ (Duty α A B jur = M3.T ∧ Duty (negate α) A B jur = M3.T)) ∧
  (∀ α A B, ¬ (Power α A B jur = M3.T ∧ Power α A B jur = M3.F))


-- ============================================================================
-- SECTION 4: CANONICAL NORMAL FORM THEOREMS (FOUNDATIONAL DUALITY)
-- ============================================================================

/-! ### 4.1 STRUCTURAL INTEGRITY OF ACTION DUALITY -/

theorem action_term_dual_neq (α : Action) : α ≠ negate α := by
  intro h
  cases α <;> contradiction

/-! ### 4.2 LIST INTEGRITY & NORMALIZATION PRESERVATION LEMMAS -/

theorem listJoint_ne_nil (α : Action) : listJoint α ≠ [] := by
  cases α <;> (intro h; contradiction)

theorem listElective_ne_nil (α : Action) : listElective α ≠ [] := by
  cases α <;> (intro h; contradiction)

theorem insertAction_ne_nil (x : Action) (l : List Action) : insertAction x l ≠ [] := by
  cases l with
  | nil => intro h; contradiction
  | cons y ys =>
    dsimp [insertAction]
    split <;> (intro h; contradiction)

theorem sortActions_ne_nil (l : List Action) (h : l ≠ []) : sortActions l ≠ [] := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    dsimp [sortActions]
    exact insertAction_ne_nil x (sortActions xs)

theorem dedupSortedActions_ne_nil (l : List Action) (h : l ≠ []) : dedupSortedActions l ≠ [] := by
  match l with
  | [] => contradiction
  | [x] =>
    dsimp [dedupSortedActions]
    intro hc; contradiction
  | x :: y :: ys =>
    dsimp [dedupSortedActions]
    split
    · exact dedupSortedActions_ne_nil (y :: ys) (by intro hc; contradiction)
    · intro hc; contradiction

theorem append_ne_nil_left (l1 l2 : List Action) (h : l1 ≠ []) : l1 ++ l2 ≠ [] := by
  cases l1 with
  | nil => contradiction
  | cons x xs => intro hc; contradiction

/-! ### 4.3 PRIVATE HOMOMORPHISM INVARIANT (ENCAPSULATED) -/

private def evalTrue : Action → Bool
  | Action.atomPos _ _  => true
  | Action.atomNeg _ _  => false
  | Action.joint a b    => evalTrue a && evalTrue b
  | Action.elective a b => evalTrue a || evalTrue b

private theorem evalTrue_negate (α : Action) : evalTrue (negate α) = ! (evalTrue α) := by
  induction α with
  | atomPos _ _ => rfl
  | atomNeg _ _ => rfl
  | joint a b iha ihb =>
    dsimp [negate, evalTrue]
    rw [iha, ihb]
    cases evalTrue a <;> cases evalTrue b <;> rfl
  | elective a b iha ihb =>
    dsimp [negate, evalTrue]
    rw [iha, ihb]
    cases evalTrue a <;> cases evalTrue b <;> rfl

private def allTrue : List Action → Bool
  | [] => true
  | x :: xs => evalTrue x && allTrue xs

private theorem allTrue_append (l1 l2 : List Action) :
    allTrue (l1 ++ l2) = (allTrue l1 && allTrue l2) := by
  induction l1 with
  | nil =>
    dsimp [allTrue]
    cases allTrue l2 <;> rfl
  | cons x xs ih =>
    dsimp [allTrue]
    rw [ih]
    cases evalTrue x <;> rfl

private theorem allTrue_insert (x : Action) (l : List Action) :
    allTrue (insertAction x l) = (evalTrue x && allTrue l) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    dsimp [insertAction]
    cases actionBle x y
    · dsimp [allTrue]
      rw [ih]
      cases evalTrue x <;> cases evalTrue y <;> rfl
    · rfl

private theorem allTrue_sort (l : List Action) :
    allTrue (sortActions l) = allTrue l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp [sortActions, allTrue]
    rw [allTrue_insert, ih]

private theorem allTrue_dedup : (l : List Action) → allTrue (dedupSortedActions l) = allTrue l
  | [] => rfl
  | [x] => rfl
  | x :: y :: ys => by
    dsimp [dedupSortedActions]
    split
    · rename_i h_eq
      have h_xy : x = y := of_decide_eq_true h_eq
      have ih := allTrue_dedup (y :: ys)
      dsimp [allTrue] at *
      rw [ih, h_xy]
      cases evalTrue y <;> rfl
    · dsimp [allTrue]
      have ih := allTrue_dedup (y :: ys)
      rw [ih]
      rfl

private theorem allTrue_listJoint (α : Action) :
    allTrue (listJoint α) = evalTrue α := by
  induction α with
  | atomPos _ _ => rfl
  | atomNeg _ _ => rfl
  | joint a b iha ihb =>
    dsimp [listJoint, allTrue, evalTrue]
    rw [ihb]
  | elective a b =>
    dsimp [listJoint, allTrue]
    cases evalTrue (Action.elective a b) <;> rfl

private theorem evalTrue_mkRightJoint : (l : List Action) → l ≠ [] → evalTrue (mkRightJoint l) = allTrue l
  | [], h => False.elim (h rfl)
  | [x], _ => by
    dsimp [mkRightJoint, allTrue]
    cases evalTrue x <;> rfl
  | x :: y :: ys, _ => by
    dsimp [mkRightJoint, evalTrue]
    have ih := evalTrue_mkRightJoint (y :: ys) (by intro hc; contradiction)
    rw [ih]
    rfl

private def anyTrue : List Action → Bool
  | [] => false
  | x :: xs => evalTrue x || anyTrue xs

private theorem anyTrue_append (l1 l2 : List Action) :
    anyTrue (l1 ++ l2) = (anyTrue l1 || anyTrue l2) := by
  induction l1 with
  | nil =>
    dsimp [anyTrue]
    cases anyTrue l2 <;> rfl
  | cons x xs ih =>
    dsimp [anyTrue]
    rw [ih]
    cases evalTrue x <;> rfl

private theorem anyTrue_insert (x : Action) (l : List Action) :
    anyTrue (insertAction x l) = (evalTrue x || anyTrue l) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    dsimp [insertAction]
    cases actionBle x y
    · dsimp [anyTrue]
      rw [ih]
      cases evalTrue x <;> cases evalTrue y <;> rfl
    · rfl

private theorem anyTrue_sort (l : List Action) :
    anyTrue (sortActions l) = anyTrue l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp [sortActions, anyTrue]
    rw [anyTrue_insert, ih]

private theorem anyTrue_dedup : (l : List Action) → anyTrue (dedupSortedActions l) = anyTrue l
  | [] => rfl
  | [x] => rfl
  | x :: y :: ys => by
    dsimp [dedupSortedActions]
    split
    · rename_i h_eq
      have h_xy : x = y := of_decide_eq_true h_eq
      have ih := anyTrue_dedup (y :: ys)
      dsimp [anyTrue] at *
      rw [ih, h_xy]
      cases evalTrue y <;> rfl
    · dsimp [anyTrue]
      have ih := anyTrue_dedup (y :: ys)
      rw [ih]
      rfl

private theorem anyTrue_listElective (α : Action) :
    anyTrue (listElective α) = evalTrue α := by
  induction α with
  | atomPos _ _ => rfl
  | atomNeg _ _ => rfl
  | joint a b =>
    dsimp [listElective, anyTrue]
    cases evalTrue (Action.joint a b) <;> rfl
  | elective a b iha ihb =>
    dsimp [listElective, anyTrue, evalTrue]
    rw [ihb]

private theorem evalTrue_mkRightElective : (l : List Action) → l ≠ [] → evalTrue (mkRightElective l) = anyTrue l
  | [], h => False.elim (h rfl)
  | [x], _ => by
    dsimp [mkRightElective, anyTrue]
    cases evalTrue x <;> rfl
  | x :: y :: ys, _ => by
    dsimp [mkRightElective, evalTrue]
    have ih := evalTrue_mkRightElective (y :: ys) (by intro hc; contradiction)
    rw [ih]
    rfl

private theorem evalTrue_acnf (α : Action) : evalTrue (ACNF α) = evalTrue α := by
  induction α with
  | atomPos name actor => rfl
  | atomNeg name actor => rfl
  | joint a b iha ihb =>
    dsimp [ACNF]
    have hl_ne : dedupSortedActions (sortActions (listJoint (ACNF a) ++ listJoint (ACNF b))) ≠ [] := by
      apply dedupSortedActions_ne_nil
      apply sortActions_ne_nil
      apply append_ne_nil_left
      exact listJoint_ne_nil (ACNF a)
    rw [evalTrue_mkRightJoint _ hl_ne]
    rw [allTrue_dedup, allTrue_sort, allTrue_append]
    rw [allTrue_listJoint, allTrue_listJoint]
    rw [iha, ihb]
    rfl
  | elective a b iha ihb =>
    dsimp [ACNF]
    have hl_ne : dedupSortedActions (sortActions (listElective (ACNF a) ++ listElective (ACNF b))) ≠ [] := by
      apply dedupSortedActions_ne_nil
      apply sortActions_ne_nil
      apply append_ne_nil_left
      exact listElective_ne_nil (ACNF a)
    rw [evalTrue_mkRightElective _ hl_ne]
    rw [anyTrue_dedup, anyTrue_sort, anyTrue_append]
    rw [anyTrue_listElective, anyTrue_listElective]
    rw [iha, ihb]
    rfl

/-! ### 4.4 THE METATHEOREM: NON-SELF-DUALITY (ZERO AXIOMS, ZERO PUBLIC ARTIFACTS) -/

private theorem acnf_not_self_dual (α : Action) : ACNF α ≠ ACNF (negate α) := by
  intro h
  have hEval : evalTrue (ACNF α) = evalTrue (ACNF (negate α)) := by rw [h]
  rw [evalTrue_acnf α] at hEval
  rw [evalTrue_acnf (negate α)] at hEval
  rw [evalTrue_negate α] at hEval
  revert hEval
  cases evalTrue α <;> intro hEval <;> contradiction

/-- Metatheorem 6.1 (Non-Self-Duality of Conduct):
    An action and its jural dual (negate α) can NEVER be semantically equivalent.
    Publicly exported with ZERO axioms and ZERO internal normalization artifacts in the public API. -/
theorem action_not_self_dual (α : Action) : ¬ ((α ≡_Σ negate α) = true) := by
  intro h
  dsimp [SemanticActionEq] at h
  have hEq : ACNF α = ACNF (negate α) := of_decide_eq_true h
  exact acnf_not_self_dual α hEq


-- ============================================================================
-- SECTION 5: THEOREMS & CANONICAL METATHEOREMS
-- ============================================================================

/-! ### 5.0 CORE ALGEBRAIC, ACTION & PREEMPTION LEMMAS -/

theorem dual_involution (α : Action) : negate (negate α) = α := by
  induction α with
  | atomPos _ _ => rfl
  | atomNeg _ _ => rfl
  | joint a b iha ihb =>
    change Action.joint (negate (negate a)) (negate (negate b)) = Action.joint a b
    rw [iha, ihb]
  | elective a b iha ihb =>
    change Action.elective (negate (negate a)) (negate (negate b)) = Action.elective a b
    rw [iha, ihb]

theorem not_M3_involutive (x : M3) : not_M3 (not_M3 x) = x := by
  cases x <;> rfl

theorem action_dual_neq (α : Action) : α ≠ negate α := by
  intro h
  cases α <;> contradiction

theorem action_not_self_dual_bool (α : Action) : (α ≡_Σ negate α) = false := by
  have h := action_not_self_dual α
  cases hbeq : (α ≡_Σ negate α)
  · rfl
  · exfalso
    exact h hbeq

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

private theorem strat_priority_asymmetry (p1 p2 : StratPriority) :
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

/-- Precedence Asymmetry Theorem:
    Strict preemption is asymmetric across jurisdictions. Two rules cannot simultaneously preempt each other. -/
theorem precedence_asymmetry (r₁ r₂ : Rule) (j₁ j₂ : Jurisdiction) :
    (HasPrecedenceOver r₁ r₂ j₁ j₂ = true ∧ HasPrecedenceOver r₂ r₁ j₂ j₁ = true) ↔ False := by
  dsimp [HasPrecedenceOver]
  exact strat_priority_asymmetry (EffectivePriorityOf r₁ j₁) (EffectivePriorityOf r₂ j₂)


/-! ### 5.1 THEOREM GROUP 1: CONJUNCTION PRODUCT HOMOMORPHISMS -/

/-- Theorem 1A: Duty distributes homomorphically over concurrent conduct under Strong Kleene conjunction. -/
theorem theorem_duty_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Duty (Action.joint X Y) A B jur = and_K (Duty X A B jur) (Duty Y A B jur) :=
  rfl

/-- Theorem 1B: Power distributes homomorphically over concurrent conduct under Strong Kleene conjunction. -/
theorem theorem_power_conjunction_product (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Power (Action.joint X Y) A B jur = and_K (Power X A B jur) (Power Y A B jur) :=
  rfl


/-! ### 5.2 THEOREM GROUP 2: COMPLETE HOHFELDIAN STRUCTURAL IDENTITIES -/

/-- Theorem 2A: First-Order Correlative Identity (Claim-Duty). -/
theorem hohfeld_claim_duty_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Claim α B A jur = Duty α A B jur :=
  rfl

/-- Theorem 2B (Part 1): Privilege is the jural opposite of duty to perform the dual action. -/
theorem hohfeld_privilege_duty_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Privilege α A B jur = not_M3 (Duty (negate α) A B jur) :=
  rfl

/-- Theorem 2B (Part 2): No-Right is the correlative of Privilege. -/
theorem hohfeld_noright_privilege_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight α B A jur = Privilege α A B jur :=
  rfl

/-- Theorem 2B (Part 3): No-Right is the jural opposite of Claim over dual conduct. -/
theorem hohfeld_noright_claim_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight α B A jur = not_M3 (Claim (negate α) B A jur) :=
  rfl

/-- Theorem 2C: Second-Order Correlative Identity (Liability-Power). -/
theorem hohfeld_liability_power_correlative (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Liability α B A jur = Power α A B jur :=
  rfl

/-- Theorem 2D (Part 1): Immunity is the jural opposite of counterparty power. -/
theorem hohfeld_immunity_power_opposite (α : Action) (B A : Agent) (jur : Jurisdiction) :
    Immunity α B A jur = not_M3 (Power α A B jur) :=
  rfl

/-- Theorem 2D (Part 2): Disability is the correlative of Immunity. -/
theorem hohfeld_disability_immunity_correlative (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Disability α A B jur = Immunity α B A jur :=
  rfl

/-- Theorem 2D (Part 3): Disability is the jural opposite of Liability. -/
theorem hohfeld_disability_liability_opposite (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Disability α A B jur = not_M3 (Liability α B A jur) :=
  rfl

theorem duty_from_privilege (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Duty α A B jur = not_M3 (Privilege (negate α) A B jur) := by
  unfold Privilege
  rw [dual_involution]
  rw [not_M3_involutive]

theorem power_from_immunity (α : Action) (A B : Agent) (jur : Jurisdiction) :
    Power α A B jur = not_M3 (Immunity α B A jur) := by
  unfold Immunity
  rw [not_M3_involutive]


/-! ### 5.3 THEOREM GROUP 3: AXIOM D DEONTIC & COMPETENCE SOUNDNESS -/

/-- Theorem 3A: First-Order Axiom D Duty Soundness. -/
theorem theorem_axiom_d_duty (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
    and_K (if Duty α A B jur == M3.T then M3.T else M3.F)
          (if Duty (negate α) A B jur == M3.T then M3.T else M3.F) = M3.F := by
  have hcons := h.2.1 α A B
  generalize hd1 : Duty α A B jur = d1
  generalize hd2 : Duty (negate α) A B jur = d2
  cases d1 <;> cases d2 <;> try rfl
  exfalso
  exact hcons ⟨hd1, hd2⟩

/-- Theorem 3B: Second-Order Axiom D Power Soundness. -/
theorem theorem_axiom_d_power (jur : Jurisdiction) (h : ConsistentJurisdiction jur) (α : Action) (A B : Agent) :
    and_K (if Power α A B jur == M3.T then M3.T else M3.F)
          (if Power α A B jur == M3.F then M3.T else M3.F) = M3.F := by
  have _ := h
  cases Power α A B jur <;> rfl

/-- Theorem 3C (Part 1): Incompatibility of Claim and Counterparty Privilege over Dual Conduct. -/
theorem claim_privilege_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ¬ (Claim α B A jur = M3.T ∧ Privilege (negate α) A B jur = M3.T) := by
  intro ⟨hClaim, hPriv⟩
  unfold Claim at hClaim
  unfold Privilege at hPriv
  rw [dual_involution] at hPriv
  rw [hClaim] at hPriv
  contradiction

/-- Theorem 3C (Part 2): Incompatibility of Legal Power and Counterparty Disability. -/
theorem power_disability_incompatibility (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ¬ (Power α A B jur = M3.T ∧ Disability α A B jur = M3.T) := by
  unfold Disability Immunity
  intro ⟨hPow, hDis⟩
  rw [hPow] at hDis
  contradiction


/-! ### 5.4 THEOREM GROUP 4: CONFLICT SCOPING, ISOLATION & NON-SELF-DEFEAT -/

/-- Theorem 4B: Modality Isolation. Primary duties and secondary powers never conflict. -/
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

/-- Theorem 4C: Remedial Action Independence / Forrester Shield.
    Distinct actions and remedial sanctions never defeat primary terms. -/
theorem isolation_action (r₁ r₂ : Rule)
    (h1 : (r₁.action ≡_Σ r₂.action) = false)
    (h2 : (r₁.action ≡_Σ negate r₂.action) = false) :
    Conflicts r₁ r₂ = false := by
  unfold Conflicts
  simp [h1, h2]

/-- Theorem 4D: Non-Self-Defeat. Proven from Action Non-Self-Duality. -/
theorem non_self_defeat (r : Rule) : Conflicts r r = false := by
  unfold Conflicts
  have hdual : (r.action ≡_Σ negate r.action) = false := action_not_self_dual_bool r.action
  simp [hdual]


/-! ### 5.5 THEOREM GROUP 5: DEONTIC PARADOX DISSOLUTION (THE SHIELDS) -/

/-- Theorem 5A: The Ross Shield for Duty. -/
theorem theorem_ross_shield_duty :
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

/-- Theorem 5B: The Competence Shield for Power. -/
theorem theorem_ross_shield_power :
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


/-! ### 5.6 THEOREM GROUP 6: COMPOSITIONAL JURAL DISTRIBUTIONS -/

/-- Theorem 6A: Claim Distribution over Concurrent Conduct. -/
theorem claim_joint_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
    Claim (Action.joint X Y) B A jur = and_K (Claim X B A jur) (Claim Y B A jur) := by
  exact theorem_duty_conjunction_product X Y A B jur

/-- Theorem 6B: Privilege Distribution over Elective Conduct. -/
theorem privilege_elective_distribution (X Y : Action) (A B : Agent) (jur : Jurisdiction) :
    Privilege (Action.elective X Y) A B jur =
      not_M3 (and_K (Duty (negate X) A B jur) (Duty (negate Y) A B jur)) := by
  unfold Privilege
  have hdual : negate (Action.elective X Y) = Action.joint (negate X) (negate Y) := rfl
  rw [hdual]
  rw [theorem_duty_conjunction_product (negate X) (negate Y) A B jur]

/-- Theorem 6C: Privilege Non-Distributivity over Concurrent Conduct. -/
theorem privilege_joint_non_distributivity :
    ∃ (X Y : Action) (A B : Agent) (jur : Jurisdiction),
      Privilege (Action.joint X Y) A B jur ≠ and_K (Privilege X A B jur) (Privilege Y A B jur) := by
  let X := Action.atomPos "p" OptionAgent.None
  let Y := Action.atomPos "q" OptionAgent.None
  let A := Agent.Alice
  let B := Agent.Bob
  let r : Rule := {
    id := "r", priority := Priority.fin 0, elements := [],
    modality := Modality.Duty, action := negate X, obligor := A, obligee := B, consequence := M3.T
  }
  let jur : Jurisdiction := { id := "J", priority := Priority.fin 0, rules := [r] }
  refine ⟨X, Y, A, B, jur, ?_⟩
  intro h
  have h1 : Privilege (Action.joint X Y) A B jur = M3.U := rfl
  have h2 : and_K (Privilege X A B jur) (Privilege Y A B jur) = M3.F := rfl
  rw [h1, h2] at h
  contradiction

/-- Theorem 6D: No-Right Distribution over Concurrent Conduct. -/
theorem noright_joint_distribution (X Y : Action) (B A : Agent) (jur : Jurisdiction) :
    NoRight (Action.joint X Y) B A jur = not_M3 (Duty (Action.elective (negate X) (negate Y)) A B jur) := by
  unfold NoRight Privilege
  rfl

/-- Theorem 6E: The Competence Shield (Immunity Non-Distributivity over Elective Transitions). -/
theorem immunity_elective_non_distributivity :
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
  have h1 : Immunity (Action.elective X Y) B A jur = M3.U := rfl
  have h2 : not_M3 (and_K (Power X A B jur) (Power Y A B jur)) = M3.F := rfl
  rw [h1, h2] at h
  contradiction


/-! ### 5.7 THEOREM GROUP 7: INSTITUTIONAL NULLITY & OPERATIONAL TERMINATION -/

/-- Theorem 7A: Hartian Institutional Nullity Metatheorem. -/
theorem hartian_institutional_nullity {σ : Type}
    (Δ : Action → Agent → Agent → Jurisdiction → σ → σ)
    (guard : ∀ α obl oblg jur st, Power α obl oblg jur ≠ M3.T → Δ α obl oblg jur st = st)
    (α : Action) (A B : Agent) (jur : Jurisdiction) (st : σ)
    (hUnauthorized : Power α A B jur ≠ M3.T) :
    Δ α A B jur st = st :=
  guard α A B jur st hUnauthorized

/-- Theorem 7B (Part 1): Total Operational Termination of Duty. -/
theorem duty_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ∃ (result : M3), Duty α A B jur = result :=
  ⟨Duty α A B jur, rfl⟩

/-- Theorem 7B (Part 2): Total Operational Termination of Power. -/
theorem power_eval_terminates (α : Action) (A B : Agent) (jur : Jurisdiction) :
    ∃ (result : M3), Power α A B jur = result :=
  ⟨Power α A B jur, rfl⟩


/-! ### 5.8 THEOREM GROUP 8: STRUCTURAL WELL-FORMEDNESS COROLLARIES -/

/-- Corollary 1: Preemption Decidability (Direct projection of conflict injectivity). -/
theorem preemption_decidability (jur : Jurisdiction) (hwf : Jurisdiction_WF jur) :
    ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) →
      (HasPrecedenceOver r₁ r₂ jur jur = true ⊻ HasPrecedenceOver r₂ r₁ jur jur = true) :=
  hwf.conflict_injective

/-- Corollary 2: Direct Irreflexivity (No 1-cycles in G*). -/
theorem no_direct_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r : Rule) (hr : r ∈ jur.rules) :
    ¬ RuleDependsOn jur r r := by
  intro hdep
  have hcycle : TransitiveClosure (RuleDependsOn jur) r r := TransitiveClosure.base hdep
  exact hwf.acyclic_dependencies r hr hcycle

/-- Corollary 3: Mutual Exclusion of Cross-Dependencies (No 2-cycles in G*). -/
theorem no_mutual_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr1 : r₁ ∈ jur.rules)
    (h12 : RuleDependsOn jur r₁ r₂) (h21 : RuleDependsOn jur r₂ r₁) : False := by
  have tc12 : TransitiveClosure (RuleDependsOn jur) r₁ r₂ := TransitiveClosure.base h12
  have tc11 : TransitiveClosure (RuleDependsOn jur) r₁ r₁ := TransitiveClosure.trans tc12 h21
  exact hwf.acyclic_dependencies r₁ hr1 tc11

/-- Corollary 4: Defeat-Prerequisite Loop Impossibility. -/
theorem defeat_prerequisite_loop_impossible (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr1 : r₁ ∈ jur.rules)
    (hDefeat : RuleDependsOn jur r₁ r₂)
    (hPrereq : RuleDependsOn jur r₂ r₁) : False := by
  exact no_mutual_dependency_cycle jur hwf r₁ r₂ hr1 hDefeat hPrereq


/-! ### 5.9 THEOREM GROUP 9: TRUTH TABLES, EQUIVALENCES & ROMAN PREEMPTION -/

theorem priority_lt_irreflexive (p : Priority) : Priority.lt p p = false := by
  cases p with
  | negInf => rfl
  | fin z =>
    change (decide (z < z)) = false
    rw [decide_eq_false_iff_not]
    omega
  | posInf => rfl

private theorem lex_superior_preemption_internal (jHigh jLow r1 r2 : Priority)
    (h : Priority.gt jHigh jLow = true) :
    StratPriority.gt ⟨jHigh, r1⟩ ⟨jLow, r2⟩ = true := by
  show (if Priority.lt jLow jHigh then true else if Priority.lt jHigh jLow then false else Priority.lt r2 r1) = true
  have hlt : Priority.lt jLow jHigh = true := h
  rw [hlt]
  rfl

private theorem lex_specialis_preemption_internal (jurPri : Priority) (rSpec rGen : Priority)
    (h : Priority.gt rSpec rGen = true) :
    StratPriority.gt ⟨jurPri, rSpec⟩ ⟨jurPri, rGen⟩ = true := by
  show (if Priority.lt jurPri jurPri then true else if Priority.lt jurPri jurPri then false else Priority.lt rGen rSpec) = true
  rw [priority_lt_irreflexive jurPri]
  exact h

/-- Theorem 9A: Lex Superior Preemption.
    Jurisdictional tier strictly dominates rule-level priority across jurisdictions. -/
theorem lex_superior_preemption (r₁ r₂ : Rule) (j₁ j₂ : Jurisdiction)
    (h : Priority.gt j₁.priority j₂.priority = true) :
    HasPrecedenceOver r₁ r₂ j₁ j₂ = true := by
  dsimp [HasPrecedenceOver, EffectivePriorityOf]
  exact lex_superior_preemption_internal j₁.priority j₂.priority r₁.priority r₂.priority h

/-- Theorem 9B: Lex Specialis Preemption.
    Local priority rank strictly governs within the same jurisdiction. -/
theorem lex_specialis_preemption (r₁ r₂ : Rule) (jur : Jurisdiction)
    (h : Priority.gt r₁.priority r₂.priority = true) :
    HasPrecedenceOver r₁ r₂ jur jur = true := by
  dsimp [HasPrecedenceOver, EffectivePriorityOf]
  exact lex_specialis_preemption_internal jur.priority r₁.priority r₂.priority h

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

theorem semanticActionEq_refl (α : Action) : (α ≡_Σ α) = true := by
  dsimp [SemanticActionEq]
  simp

theorem semanticActionEq_symm {α β : Action} (h : (α ≡_Σ β) = true) : (β ≡_Σ α) = true := by
  dsimp [SemanticActionEq] at *
  have hEq : ACNF α = ACNF β := of_decide_eq_true h
  rw [hEq]
  simp

theorem semanticActionEq_trans {α β γ : Action}
    (h1 : (α ≡_Σ β) = true) (h2 : (β ≡_Σ γ) = true) : (α ≡_Σ γ) = true := by
  dsimp [SemanticActionEq] at *
  have h1Eq : ACNF α = ACNF β := of_decide_eq_true h1
  have h2Eq : ACNF β = ACNF γ := of_decide_eq_true h2
  rw [h1Eq, h2Eq]
  simp

theorem action_dual_joint (α β : Action) :
    negate (Action.joint α β) = Action.elective (negate α) (negate β) :=
  rfl

theorem action_dual_elective (α β : Action) :
    negate (Action.elective α β) = Action.joint (negate α) (negate β) :=
  rfl

theorem connective_truth_table_verification :
    and_K M3.T M3.T = M3.T ∧ or_K M3.T M3.T = M3.T ∧
    and_K M3.T M3.F = M3.F ∧ or_K M3.T M3.F = M3.T ∧
    and_K M3.T M3.U = M3.U ∧ or_K M3.T M3.U = M3.T ∧
    and_K M3.F M3.T = M3.F ∧ or_K M3.F M3.T = M3.T ∧
    and_K M3.F M3.F = M3.F ∧ or_K M3.F M3.F = M3.F ∧
    and_K M3.F M3.U = M3.F ∧ or_K M3.F M3.U = M3.U ∧
    and_K M3.U M3.T = M3.U ∧ or_K M3.U M3.T = M3.T ∧
    and_K M3.U M3.F = M3.F ∧ or_K M3.U M3.F = M3.U ∧
    and_K M3.U M3.U = M3.U ∧ or_K M3.U M3.U = M3.U := by
  repeat (first | constructor | rfl)
