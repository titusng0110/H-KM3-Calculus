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

namespace Internal

/-- Three-valued normative inference: affirmation, denial, or abstention. -/
private inductive M3 where
  | T : M3
  | F : M3
  | U : M3
  deriving DecidableEq, Repr

end Internal

open Internal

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
  | RequireAction : (action : Action) → (expected : Bool) → Element
  | RequireDuty  : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : Bool) → Element
  | RequirePower : (action : Action) → (obligor : Agent) → (obligee : Agent) → (expected : Bool) → Element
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
  consequence : Bool
  deriving DecidableEq, Repr

/-- An autonomous, immutable formal normative order. -/
structure Jurisdiction where
  id       : String
  priority : Priority
  rules    : List Rule
  /-- The complete Boolean observation function for this exact snapshot. -/
  observe  : Action → Bool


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

namespace Internal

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

end Internal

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

namespace Internal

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

end Internal


/-! ### 3.5 PUBLIC API: ACTION EQUIVALENCE -/

def SemanticActionEq (α β : Action) : Bool :=
  ACNF α == ACNF β

infix:50 " ≡_Σ " => SemanticActionEq


/-! ### 3.6 INTERNAL: THREE-VALUED LOGIC & KLEENE CONNECTIVES -/

namespace Internal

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

end Internal


/-! ### 3.7 PUBLIC API: RULE CONFLICT DETECTION -/

def Conflicts (r₁ r₂ : Rule) : Bool :=
  (r₁.modality == r₂.modality) &&
  (r₁.obligor == r₂.obligor) &&
  (r₁.obligee == r₂.obligee) &&
  (((r₁.modality == Modality.Duty) && r₁.consequence && r₂.consequence &&
      (r₁.action ≡_Σ negate r₂.action)) ||
   ((r₁.action ≡_Σ r₂.action) && r₁.consequence != r₂.consequence))


/-! ### 3.8 INTERNAL PLUMBING: EXTENDED DEPENDENCY GRAPH (G*) -/

inductive TransitiveClosure {α : Type} (R : α → α → Prop) : α → α → Prop where
  | base  {x y : α}   : R x y → TransitiveClosure R x y
  | trans {x y z : α} : TransitiveClosure R x y → R y z → TransitiveClosure R x z

namespace Internal

/-- A joint query recursively consults its constituent actions. -/
def queryDependsOnAction (candidate : Action) : Action → Bool
  | .joint left right =>
    queryDependsOnAction candidate left || queryDependsOnAction candidate right
  | act => candidate ≡_Σ act

end Internal

inductive RuleDependsOn (jur : Jurisdiction) : Rule → Rule → Prop where
  | depDuty (r₁ r₂ : Rule) (act : Action) (obl oblg : Agent) (exp : Bool) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Element.RequireDuty act obl oblg exp ∈ r₁.elements →
      r₂.modality = Modality.Duty →
      queryDependsOnAction r₂.action act = true →
      RuleDependsOn jur r₁ r₂
  | depPower (r₁ r₂ : Rule) (act : Action) (obl oblg : Agent) (exp : Bool) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Element.RequirePower act obl oblg exp ∈ r₁.elements →
      r₂.modality = Modality.Power →
      queryDependsOnAction r₂.action act = true →
      RuleDependsOn jur r₁ r₂
  | depDefeat (r₁ r₂ : Rule) :
      r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      Conflicts r₂ r₁ = true →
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

namespace Internal

/-- Computable decision procedure for the extended dependency relation `RuleDependsOn`. -/
def ruleDependsOnBool (jur : Jurisdiction) (r₁ r₂ : Rule) : Bool :=
  let depDuty := r₁.elements.any (fun
    | Element.RequireDuty act _ _ _ =>
      r₂.modality == Modality.Duty && queryDependsOnAction r₂.action act
    | _ => false
  )
  let depPower := r₁.elements.any (fun
    | Element.RequirePower act _ _ _ =>
      r₂.modality == Modality.Power && queryDependsOnAction r₂.action act
    | _ => false
  )
  let depDefeat :=
    Conflicts r₂ r₁ && HasPrecedenceOver r₂ r₁ jur jur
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
  let rec dfs (curr : Rule) (path : List Rule) (fuel : Nat) : Option (List String) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      let targets := jur.rules.filter (fun r => ruleDependsOnBool jur curr r)
      targets.findSome? (fun next =>
        if path.any (· == next) then
          some (((next :: curr :: path).reverse).map (·.id))
        else
          dfs next (curr :: path) fuel
      )
  match jur.rules.findSome? (fun r => dfs r [] maxDepth) with
  | some cycle => Except.error (ValidationError.cyclicDependency cycle)
  | none => Except.ok ()

end Internal

/-- Primary static validation function for external compilers and tooling. -/
def validateJurisdiction (jur : Jurisdiction) : Except ValidationError Unit := do
  checkIntraInjectivity jur.rules
  checkConflictInjectivity jur
  checkAcyclicDependencies jur

/-- Decidable boolean predicate wrapper for fast runtime checks. -/
def JurisdictionIsWellFormed (jur : Jurisdiction) : Bool :=
  (validateJurisdiction jur).isOk


/-! ### 3.11 INTERNAL PLUMBING: ACYCLIC DYNAMIC DETACHMENT ENGINE -/

namespace Internal

def Action.size : Action → Nat
  | Action.atomPos _ _ => 1
  | Action.atomNeg _ _ => 1
  | Action.joint a b => 1 + Action.size a + Action.size b
  | Action.elective a b => 1 + Action.size a + Action.size b

def maxRule (jur : Jurisdiction) (r1 r2 : Rule) : Rule :=
  if HasPrecedenceOver r1 r2 jur jur then r1 else r2

def argmaxRule (jur : Jurisdiction) : List Rule → Option Rule
  | [] => none
  | r :: rs =>
    match argmaxRule jur rs with
    | none => some r
    | some best => some (maxRule jur r best)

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

end Internal

theorem action_not_self_dual (α : Action) : ¬ ((α ≡_Σ negate α) = true) :=
  Internal.action_not_self_dual α

theorem dual_involution (α : Action) : negate (negate α) = α :=
  Internal.dual_involution α

theorem action_dual_neq (α : Action) : α ≠ negate α :=
  Internal.action_dual_neq α

theorem action_not_self_dual_bool (α : Action) : (α ≡_Σ negate α) = false :=
  Internal.action_not_self_dual_bool α

theorem priority_asymmetry (p₁ p₂ : Priority) :
    (Priority.gt p₁ p₂ = true ∧ Priority.gt p₂ p₁ = true) ↔ False :=
  Internal.priority_asymmetry p₁ p₂

theorem precedence_asymmetry (r₁ r₂ : Rule) (j₁ j₂ : Jurisdiction) :
    (HasPrecedenceOver r₁ r₂ j₁ j₂ = true ∧ HasPrecedenceOver r₂ r₁ j₂ j₁ = true) ↔ False :=
  Internal.precedence_asymmetry r₁ r₂ j₁ j₂

theorem isolation_modality (r₁ r₂ : Rule) (h : r₁.modality ≠ r₂.modality) :
    Conflicts r₁ r₂ = false :=
  Internal.isolation_modality r₁ r₂ h

theorem isolation_action (r₁ r₂ : Rule)
    (h₁ : (r₁.action ≡_Σ r₂.action) = false)
    (h₂ : (r₁.action ≡_Σ negate r₂.action) = false) :
    Conflicts r₁ r₂ = false :=
  Internal.isolation_action r₁ r₂ h₁ h₂

theorem non_self_defeat (r : Rule) : Conflicts r r = false :=
  Internal.non_self_defeat r

theorem preemption_decidability (jur : Jurisdiction) (hwf : Jurisdiction_WF jur) :
    ∀ r₁ r₂, r₁ ∈ jur.rules → r₂ ∈ jur.rules →
      (r₁ ≠ r₂ ∧ Conflicts r₁ r₂ = true) →
      (HasPrecedenceOver r₁ r₂ jur jur = true ⊻ HasPrecedenceOver r₂ r₁ jur jur = true) :=
  Internal.preemption_decidability jur hwf

theorem no_direct_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r : Rule) (hr : r ∈ jur.rules) : ¬ RuleDependsOn jur r r :=
  Internal.no_direct_dependency_cycle jur hwf r hr

theorem no_mutual_dependency_cycle (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr : r₁ ∈ jur.rules)
    (h₁ : RuleDependsOn jur r₁ r₂) (h₂ : RuleDependsOn jur r₂ r₁) : False :=
  Internal.no_mutual_dependency_cycle jur hwf r₁ r₂ hr h₁ h₂

theorem defeat_prerequisite_loop_impossible (jur : Jurisdiction) (hwf : Jurisdiction_WF jur)
    (r₁ r₂ : Rule) (hr : r₁ ∈ jur.rules)
    (h₁ : RuleDependsOn jur r₁ r₂) (h₂ : RuleDependsOn jur r₂ r₁) : False :=
  Internal.defeat_prerequisite_loop_impossible jur hwf r₁ r₂ hr h₁ h₂

theorem priority_lt_irreflexive (p : Priority) : Priority.lt p p = false :=
  Internal.priority_lt_irreflexive p

theorem lex_superior_preemption (r₁ r₂ : Rule) (j₁ j₂ : Jurisdiction)
    (h : Priority.gt j₁.priority j₂.priority = true) :
    HasPrecedenceOver r₁ r₂ j₁ j₂ = true :=
  Internal.lex_superior_preemption r₁ r₂ j₁ j₂ h

theorem lex_specialis_preemption (r₁ r₂ : Rule) (jur : Jurisdiction)
    (h : Priority.gt r₁.priority r₂.priority = true) :
    HasPrecedenceOver r₁ r₂ jur jur = true :=
  Internal.lex_specialis_preemption r₁ r₂ jur h

theorem semanticActionEq_refl (α : Action) : (α ≡_Σ α) = true :=
  Internal.semanticActionEq_refl α

theorem semanticActionEq_symm {α β : Action} (h : (α ≡_Σ β) = true) :
    (β ≡_Σ α) = true :=
  Internal.semanticActionEq_symm h

theorem semanticActionEq_trans {α β γ : Action}
    (h₁ : (α ≡_Σ β) = true) (h₂ : (β ≡_Σ γ) = true) : (α ≡_Σ γ) = true :=
  Internal.semanticActionEq_trans h₁ h₂

theorem action_dual_joint (α β : Action) :
    negate (Action.joint α β) = Action.elective (negate α) (negate β) :=
  Internal.action_dual_joint α β

theorem action_dual_elective (α β : Action) :
    negate (Action.elective α β) = Action.joint (negate α) (negate β) :=
  Internal.action_dual_elective α β

/-! Successful snapshot queries return binary positions. Evaluation errors are
    separate from legal positions and are never converted into false answers. -/

inductive EvaluationError where
  | invalidJurisdiction : ValidationError → EvaluationError
  | cyclicEvaluation : EvaluationError
  | evaluationLimit : EvaluationError
  deriving DecidableEq, Repr

namespace Internal

private def elementActionSize : Element → Nat
  | .RequireAction act _ => Action.size act
  | .RequireDuty act _ _ _ => Action.size act
  | .RequirePower act _ _ _ => Action.size act

private def snapshotLimit (jur : Jurisdiction) (act : Action) : Nat :=
  let totalSize := jur.rules.foldl
    (fun n r => n + Action.size r.action +
      r.elements.foldl (fun m e => m + elementActionSize e) 0) 0
  (jur.rules.length + 1) * (totalSize + Action.size act + 10) * 8

mutual
  private def snapshotQuery (jur : Jurisdiction) (fuel : Nat) (stack : List Rule)
      (modality : Modality) (act : Action) (obl oblg : Agent) :
      Except EvaluationError M3 :=
    match fuel with
    | 0 => .error .evaluationLimit
    | fuel + 1 => do
      match act with
      | .joint x y =>
        let left ← snapshotQuery jur fuel stack modality x obl oblg
        let right ← snapshotQuery jur fuel stack modality y obl oblg
        pure (and_K left right)
      | _ =>
        let candidates := jur.rules.filter fun r =>
          r.modality == modality && r.obligor == obl && r.obligee == oblg &&
            (r.action ≡_Σ act)
        let active ← candidates.filterM (snapshotRule jur fuel stack)
        match argmaxRule jur active with
        | none => pure .U
        | some r => pure (if r.consequence then .T else .F)

  private def snapshotRule (jur : Jurisdiction) (fuel : Nat) (stack : List Rule)
      (r : Rule) : Except EvaluationError Bool :=
    match fuel with
    | 0 => .error .evaluationLimit
    | fuel + 1 => do
      if stack.contains r then
        throw .cyclicEvaluation
      let stack := r :: stack
      let satisfied ← r.elements.allM (snapshotElement jur fuel stack)
      if !satisfied then
        pure false
      else
        let higher := jur.rules.filter fun r' =>
          HasPrecedenceOver r' r jur jur && Conflicts r' r
        let defeated ← higher.anyM (snapshotRule jur fuel stack)
        pure (!defeated)

  private def snapshotElement (jur : Jurisdiction) (fuel : Nat) (stack : List Rule)
      (e : Element) : Except EvaluationError Bool :=
    match fuel with
    | 0 => .error .evaluationLimit
    | fuel + 1 => do
      match e with
      | .RequireAction act expected => pure (jur.observe act == expected)
      | .RequireDuty act obl oblg expected =>
        let actual ← snapshotQuery jur fuel stack .Duty act obl oblg
        pure ((actual == .T) == expected)
      | .RequirePower act obl oblg expected =>
        let actual ← snapshotQuery jur fuel stack .Power act obl oblg
        pure ((actual == .T) == expected)
end

private def checkedQuery (jur : Jurisdiction) (modality : Modality)
    (act : Action) (obl oblg : Agent) : Except EvaluationError M3 :=
  match act with
  | .joint left right => do
    let l ← checkedQuery jur modality left obl oblg
    let r ← checkedQuery jur modality right obl oblg
    pure (and_K l r)
  | _ => do
    match validateJurisdiction jur with
    | .error err => throw (.invalidJurisdiction err)
    | .ok () => snapshotQuery jur (snapshotLimit jur act) [] modality act obl oblg

private def checkedElement (jur : Jurisdiction) (e : Element) :
    Except EvaluationError Bool := do
  match validateJurisdiction jur with
  | .error err => throw (.invalidJurisdiction err)
  | .ok () =>
    let act := match e with
      | .RequireAction act _ => act
      | .RequireDuty act _ _ _ => act
      | .RequirePower act _ _ _ => act
    snapshotElement jur (snapshotLimit jur act) [] e

private def position (value : M3) : Bool := value == .T
private def oppositePosition (value : M3) : Bool := not_M3 value == .T

private theorem position_and (x y : Except EvaluationError M3) :
    (do let a ← x; let b ← y; pure (and_K a b)).map position =
      (do let a ← x.map position; let b ← y.map position; pure (a && b)) := by
  cases x with
  | error _ => rfl
  | ok a =>
    cases y with
    | error _ => cases a <;> rfl
    | ok b => cases a <;> cases b <;> rfl

private theorem opposite_and (x y : Except EvaluationError M3) :
    (do let a ← x; let b ← y; pure (and_K a b)).map oppositePosition =
      (do let a ← x.map oppositePosition; let b ← y.map oppositePosition; pure (a || b)) := by
  cases x with
  | error _ => rfl
  | ok a =>
    cases y with
    | error _ => cases a <;> rfl
    | ok b => cases a <;> cases b <;> rfl

private theorem negative_excludes_positive (x : Except EvaluationError M3)
    (h : x.map oppositePosition = .ok true) : x.map position = .ok false := by
  cases x with
  | error _ => contradiction
  | ok value => cases value <;> simp [Except.map, oppositePosition, position, not_M3] at *

end Internal

def CheckElement (e : Element) (jur : Jurisdiction) : Except EvaluationError Bool :=
  Internal.checkedElement jur e

def Duty (act : Action) (obl oblg : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  (Internal.checkedQuery jur .Duty act obl oblg).map Internal.position

def Claim (act : Action) (oblg obl : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  Duty act obl oblg jur

/-- Silence does not create a privilege: a denial of the duty to refrain is
    required. -/
def Privilege (act : Action) (obl oblg : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  (Internal.checkedQuery jur .Duty (negate act) obl oblg).map Internal.oppositePosition

def NoRight (act : Action) (oblg obl : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  Privilege act obl oblg jur

def Power (act : Action) (obl oblg : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  (Internal.checkedQuery jur .Power act obl oblg).map Internal.position

def Liability (act : Action) (oblg obl : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  Power act obl oblg jur

def Immunity (act : Action) (oblg obl : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  (Internal.checkedQuery jur .Power act obl oblg).map Internal.oppositePosition

def Disability (act : Action) (obl oblg : Agent) (jur : Jurisdiction) :
    Except EvaluationError Bool :=
  Immunity act oblg obl jur

theorem theorem_duty_conjunction_product (x y : Action) (a b : Agent)
    (jur : Jurisdiction) :
    _root_.Duty (.joint x y) a b jur =
      (do let left ← _root_.Duty x a b jur
          let right ← _root_.Duty y a b jur
          pure (left && right)) := by
  unfold _root_.Duty
  exact Internal.position_and
    (Internal.checkedQuery jur .Duty x a b) (Internal.checkedQuery jur .Duty y a b)

theorem theorem_power_conjunction_product (x y : Action) (a b : Agent)
    (jur : Jurisdiction) :
    _root_.Power (.joint x y) a b jur =
      (do let left ← _root_.Power x a b jur
          let right ← _root_.Power y a b jur
          pure (left && right)) := by
  unfold _root_.Power
  exact Internal.position_and
    (Internal.checkedQuery jur .Power x a b) (Internal.checkedQuery jur .Power y a b)

theorem hohfeld_claim_duty_correlative (act : Action) (oblg obl : Agent)
    (jur : Jurisdiction) : _root_.Claim act oblg obl jur = _root_.Duty act obl oblg jur := rfl

theorem hohfeld_noright_privilege_correlative (act : Action) (oblg obl : Agent)
    (jur : Jurisdiction) : _root_.NoRight act oblg obl jur = _root_.Privilege act obl oblg jur := rfl

theorem hohfeld_liability_power_correlative (act : Action) (oblg obl : Agent)
    (jur : Jurisdiction) : _root_.Liability act oblg obl jur = _root_.Power act obl oblg jur := rfl

theorem hohfeld_disability_immunity_correlative (act : Action) (obl oblg : Agent)
    (jur : Jurisdiction) : _root_.Disability act obl oblg jur = _root_.Immunity act oblg obl jur := rfl

theorem hohfeld_privilege_duty_opposite (act : Action) (obl oblg : Agent)
    (jur : Jurisdiction) (h : _root_.Privilege act obl oblg jur = .ok true) :
    _root_.Duty (negate act) obl oblg jur = .ok false :=
  Internal.negative_excludes_positive _ h

theorem hohfeld_noright_claim_opposite (act : Action) (oblg obl : Agent)
    (jur : Jurisdiction) (h : _root_.NoRight act oblg obl jur = .ok true) :
    _root_.Claim (negate act) oblg obl jur = .ok false :=
  Internal.negative_excludes_positive _ h

theorem hohfeld_immunity_power_opposite (act : Action) (oblg obl : Agent)
    (jur : Jurisdiction) (h : _root_.Immunity act oblg obl jur = .ok true) :
    _root_.Power act obl oblg jur = .ok false :=
  Internal.negative_excludes_positive _ h

theorem hohfeld_disability_liability_opposite (act : Action) (obl oblg : Agent)
    (jur : Jurisdiction) (h : _root_.Disability act obl oblg jur = .ok true) :
    _root_.Liability act oblg obl jur = .ok false :=
  Internal.negative_excludes_positive _ h

theorem privilege_to_refrain_excludes_duty (act : Action) (obl oblg : Agent) (jur : Jurisdiction)
    (h : _root_.Privilege (negate act) obl oblg jur = .ok true) :
    _root_.Duty act obl oblg jur = .ok false := by
  have result := _root_.hohfeld_privilege_duty_opposite (negate act) obl oblg jur h
  simpa [_root_.dual_involution] using result

theorem immunity_excludes_power (act : Action) (obl oblg : Agent) (jur : Jurisdiction)
    (h : _root_.Immunity act oblg obl jur = .ok true) :
    _root_.Power act obl oblg jur = .ok false :=
  _root_.hohfeld_immunity_power_opposite act oblg obl jur h

theorem claim_joint_distribution (x y : Action) (oblg obl : Agent) (jur : Jurisdiction) :
    _root_.Claim (.joint x y) oblg obl jur =
      (do let left ← _root_.Claim x oblg obl jur
          let right ← _root_.Claim y oblg obl jur
          pure (left && right)) :=
  _root_.theorem_duty_conjunction_product x y obl oblg jur

theorem privilege_elective_distribution (x y : Action) (obl oblg : Agent)
    (jur : Jurisdiction) :
    _root_.Privilege (.elective x y) obl oblg jur =
      (do let left ← _root_.Privilege x obl oblg jur
          let right ← _root_.Privilege y obl oblg jur
          pure (left || right)) := by
  unfold _root_.Privilege
  exact Internal.opposite_and
    (Internal.checkedQuery jur .Duty (negate x) obl oblg)
    (Internal.checkedQuery jur .Duty (negate y) obl oblg)

theorem noright_joint_distribution (x y : Action) (oblg obl : Agent)
    (jur : Jurisdiction) :
    _root_.NoRight (.joint x y) oblg obl jur =
      _root_.NoRight (negate (.elective (negate x) (negate y))) oblg obl jur := by
  simp only [negate, _root_.dual_involution]

/-- Absence of a duty is not, by itself, an affirmative privilege. -/
theorem duty_absence_does_not_imply_privilege :
    ∃ (act : Action) (obl oblg : Agent) (jur : Jurisdiction),
      _root_.Duty (negate act) obl oblg jur = .ok false ∧
      _root_.Privilege act obl oblg jur = .ok false := by
  let act := Action.atomPos "p" OptionAgent.None
  let jur : Jurisdiction := {
    id := "empty", priority := .fin 0, rules := [], observe := fun _ => false }
  exact ⟨act, .Alice, .Bob, jur, rfl, rfl⟩

/-- Absence of a power is not, by itself, an affirmative immunity. -/
theorem power_absence_does_not_imply_immunity :
    ∃ (act : Action) (obl oblg : Agent) (jur : Jurisdiction),
      _root_.Power act obl oblg jur = .ok false ∧
      _root_.Immunity act oblg obl jur = .ok false := by
  let act := Action.atomPos "p" OptionAgent.None
  let jur : Jurisdiction := {
    id := "empty", priority := .fin 0, rules := [], observe := fun _ => false }
  exact ⟨act, .Alice, .Bob, jur, rfl, rfl⟩

/-- A changed observation can activate a duty without changing the rules. -/
theorem observation_switch_can_activate_duty :
    ∃ (act trigger : Action) (obl oblg : Agent) (before after : Jurisdiction),
      before.id = after.id ∧ before.priority = after.priority ∧
      before.rules = after.rules ∧
      before.observe trigger = false ∧ after.observe trigger = true ∧
      _root_.Duty act obl oblg before = .ok false ∧
      _root_.Duty act obl oblg after = .ok true := by
  let act := Action.atomPos "act" OptionAgent.None
  let trigger := Action.atomPos "trigger" OptionAgent.None
  let rule : Rule := {
    id := "conditional", priority := .fin 0,
    elements := [.RequireAction trigger true], modality := .Duty,
    action := act, obligor := .Alice, obligee := .Bob, consequence := true }
  let before : Jurisdiction := {
    id := "J", priority := .fin 0, rules := [rule], observe := fun _ => false }
  let after : Jurisdiction := { before with observe := fun observed => observed == trigger }
  exact ⟨act, trigger, .Alice, .Bob, before, after, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Binary normative consistency is a substantive property, not a consequence
    of structural well-formedness alone. -/
def ConsistentJurisdiction (jur : Jurisdiction) : Prop :=
  Jurisdiction_WF jur ∧
    ∀ act obl oblg, ¬ (_root_.Duty act obl oblg jur = .ok true ∧
      _root_.Duty (negate act) obl oblg jur = .ok true)

theorem theorem_axiom_d_duty (jur : Jurisdiction) (h : _root_.ConsistentJurisdiction jur)
    (act : Action) (obl oblg : Agent) :
    ¬ (_root_.Duty act obl oblg jur = .ok true ∧
       _root_.Duty (negate act) obl oblg jur = .ok true) :=
  h.2 act obl oblg

theorem theorem_axiom_d_power (jur : Jurisdiction) (_h : _root_.ConsistentJurisdiction jur)
    (act : Action) (obl oblg : Agent) :
    ¬ (_root_.Power act obl oblg jur = .ok true ∧
       _root_.Power act obl oblg jur = .ok false) := by
  intro ⟨htrue, hfalse⟩
  rw [htrue] at hfalse
  cases hfalse

/-- Conditional nullity: a state transformer with the stated guard is the
    identity when power is absent. -/
theorem hartian_institutional_nullity {σ : Type}
    (Δ : Action → Agent → Agent → Jurisdiction → σ → σ)
    (guard : ∀ act obl oblg jur st, _root_.Power act obl oblg jur = .ok false →
      Δ act obl oblg jur st = st)
    (act : Action) (obl oblg : Agent) (jur : Jurisdiction) (st : σ)
    (h : _root_.Power act obl oblg jur = .ok false) :
    Δ act obl oblg jur st = st :=
  guard act obl oblg jur st h

theorem claim_privilege_incompatibility (act : Action) (obl oblg : Agent)
    (jur : Jurisdiction) :
    ¬ (_root_.Claim act oblg obl jur = .ok true ∧
       _root_.Privilege (negate act) obl oblg jur = .ok true) := by
  intro ⟨hclaim, hprivilege⟩
  unfold _root_.Claim _root_.Duty at hclaim
  unfold _root_.Privilege at hprivilege
  rw [Internal.dual_involution] at hprivilege
  cases hquery : Internal.checkedQuery jur .Duty act obl oblg with
  | error err => simp [hquery, Except.map] at hclaim
  | ok value =>
    cases value <;>
      simp [hquery, Except.map, Internal.position, Internal.oppositePosition, Internal.not_M3] at *

theorem power_disability_incompatibility (act : Action) (obl oblg : Agent)
    (jur : Jurisdiction) :
    ¬ (_root_.Power act obl oblg jur = .ok true ∧
       _root_.Disability act obl oblg jur = .ok true) := by
  intro ⟨hpower, hdisability⟩
  unfold _root_.Power at hpower
  unfold _root_.Disability _root_.Immunity at hdisability
  cases hquery : Internal.checkedQuery jur .Power act obl oblg with
  | error err => simp [hquery, Except.map] at hpower
  | ok value =>
    cases value <;>
      simp [hquery, Except.map, Internal.position, Internal.oppositePosition, Internal.not_M3] at *

/-- An affirmative duty does not entail a duty over an elective action. -/
theorem theorem_ross_shield_duty :
    ∃ (x y : Action) (a b : Agent) (jur : Jurisdiction),
      _root_.Duty x a b jur = .ok true ∧
      _root_.Duty (.elective x y) a b jur = .ok false := by
  let x := Action.atomPos "p" OptionAgent.None
  let y := Action.atomPos "q" OptionAgent.None
  let r : Rule := {
    id := "r", priority := .fin 0, elements := [], modality := .Duty,
    action := x, obligor := .Alice, obligee := .Bob, consequence := true }
  let jur : Jurisdiction := {
    id := "J", priority := .fin 0, rules := [r], observe := fun _ => false }
  exact ⟨x, y, .Alice, .Bob, jur, rfl, rfl⟩

/-- A privilege for a joint action need not be a conjunction of the
    privileges for its components. -/
theorem privilege_joint_non_distributivity :
    ∃ (x y : Action) (a b : Agent) (jur : Jurisdiction),
      _root_.Privilege (.joint x y) a b jur = .ok true ∧
      _root_.Privilege x a b jur = .ok false ∧
      _root_.Privilege y a b jur = .ok false := by
  let x := Action.atomPos "p" OptionAgent.None
  let y := Action.atomPos "q" OptionAgent.None
  let r : Rule := {
    id := "r", priority := .fin 0, elements := [], modality := .Duty,
    action := negate (.joint x y), obligor := .Alice, obligee := .Bob,
    consequence := false }
  let jur : Jurisdiction := {
    id := "J", priority := .fin 0, rules := [r], observe := fun _ => false }
  exact ⟨x, y, .Alice, .Bob, jur, rfl, rfl, rfl⟩

/-- Immunity against an elective action is not determined by the separate
    powers over its components. -/
theorem immunity_elective_non_distributivity :
    ∃ (x y : Action) (a b : Agent) (jur : Jurisdiction),
      _root_.Immunity (.elective x y) b a jur = .ok true ∧
      _root_.Power x a b jur = .ok true ∧
      _root_.Power y a b jur = .ok true := by
  let x := Action.atomPos "p" OptionAgent.None
  let y := Action.atomPos "q" OptionAgent.None
  let r₁ : Rule := {
    id := "r1", priority := .fin 0, elements := [], modality := .Power,
    action := x, obligor := .Alice, obligee := .Bob, consequence := true }
  let r₂ : Rule := {
    id := "r2", priority := .fin 1, elements := [], modality := .Power,
    action := y, obligor := .Alice, obligee := .Bob, consequence := true }
  let r₃ : Rule := {
    id := "r3", priority := .fin 2, elements := [], modality := .Power,
    action := .elective x y, obligor := .Alice, obligee := .Bob, consequence := false }
  let jur : Jurisdiction := {
    id := "J", priority := .fin 0, rules := [r₁, r₂, r₃], observe := fun _ => false }
  exact ⟨x, y, .Alice, .Bob, jur, rfl, rfl, rfl⟩

/-- Results include errors; this statement does not assert every query succeeds. -/
theorem duty_eval_terminates (act : Action) (obl oblg : Agent) (jur : Jurisdiction) :
    ∃ result : Except EvaluationError Bool, _root_.Duty act obl oblg jur = result :=
  ⟨_root_.Duty act obl oblg jur, rfl⟩

theorem power_eval_terminates (act : Action) (obl oblg : Agent) (jur : Jurisdiction) :
    ∃ result : Except EvaluationError Bool, _root_.Power act obl oblg jur = result :=
  ⟨_root_.Power act obl oblg jur, rfl⟩

/-- A power over an action does not entail power over an elective action. -/
theorem theorem_ross_shield_power :
    ∃ (x y : Action) (a b : Agent) (jur : Jurisdiction),
      _root_.Power x a b jur = .ok true ∧
      _root_.Power (.elective x y) a b jur = .ok false := by
  let x := Action.atomPos "p" OptionAgent.None
  let y := Action.atomPos "q" OptionAgent.None
  let r : Rule := {
    id := "r", priority := .fin 0, elements := [], modality := .Power,
    action := x, obligor := .Alice, obligee := .Bob, consequence := true }
  let jur : Jurisdiction := {
    id := "J", priority := .fin 0, rules := [r], observe := fun _ => false }
  exact ⟨x, y, .Alice, .Bob, jur, rfl, rfl⟩
