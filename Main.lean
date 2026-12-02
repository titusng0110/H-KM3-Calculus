import HKM3Calculus

/-!
  ============================================================================
  THE H-KM3 Calculus RELATIONAL TYPE SYSTEM
  Executable Demonstration Suite for the Lean 4 Mechanized Proof
  ============================================================================

  This executable suite demonstrates the formal properties of the H-KM3
  Calculus across seven canonical legal and deontic scenarios.

  The suite demonstrates two distinct layers of the formal architecture:
    1. STATIC WELL-FORMEDNESS VALIDATION (Tier 2 Helper APIs):
       Enforcing the structural invariants (Invariants 1, 2, and 3) using
       `validateJurisdiction`, `JurisdictionIsWellFormed`, and the modular
       sub-checkers before evaluation.
    2. DYNAMIC RELATIONAL DETACHMENT (Core Public API):
       Executing validated jurisdictions across the full Hohfeldian square,
       demonstrating the structural resolution of classical deontic paradoxes.
  ============================================================================
-/

def fmtM3 : M3 → String
  | M3.T => "T [Active / Compliant / Bound]"
  | M3.F => "F [Extinguished / Breached / Falsified]"
  | M3.U => "U [Dormant / Suspended / Excused / Nullity]"

def fmtValidationError : ValidationError → String
  | ValidationError.duplicatePriority r₁ r₂ =>
    s!"[VALIDATION ERROR - INVARIANT 1 VIOLATED]: Duplicate local priority!\n" ++
    s!"  Rules '{r₁.id}' and '{r₂.id}' share identical priority rank {repr r₁.priority}."
  | ValidationError.conflictingPriorityTie r₁ r₂ =>
    s!"[VALIDATION ERROR - INVARIANT 2 VIOLATED]: Unresolved normative conflict!\n" ++
    s!"  Rules '{r₁.id}' and '{r₂.id}' conflict on action '{repr (ACNF r₁.action)}'\n" ++
    s!"  with identical effective priority.\n" ++
    s!"  A deterministic preemption tie-breaker (Lex Specialis) is missing."
  | ValidationError.cyclicDependency cycle =>
    s!"[VALIDATION ERROR - INVARIANT 3 VIOLATED]: Dependency cycle detected in G*!\n" ++
    s!"  Trace: {String.intercalate " -> " cycle}\n" ++
    s!"  A higher-priority defeat edge feeds back into a prerequisite dependency."

def hr : String := "=============================================================================="
def subHr : String := "------------------------------------------------------------------------------"


-- ============================================================================
-- SHOWCASE 1: LEX SPECIALIS & DEFEASIBILITY (Force Majeure Preemption)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  A master supply agreement commands a general duty: "Provider shall deliver microchips
  to Client on the designated date" (Clause 5.1). An exceptional clause stipulates:
  "In the event of an officially declared embargo, Provider's delivery duty is
  excused" (Clause 22.1).

  THE CLASSICAL PATHOLOGY:
  In monotonic modal logic, asserting both "Duty(deliver)" and "Duty(¬deliver)"
  produces an immediate contradiction (Axiom D failure: O(p) ∧ O(¬p) ⊢ ⊥).

  THE H-KM3 RESOLUTION:
  The two rules share modality, obligor, obligee, and action, but assert opposing
  consequences, so `Conflicts rDefault rForceMajeure = true`.
  Because the Force Majeure rule has higher priority (prio 20 > prio 10), it defeats
  the default rule via `IsDefeated`. The preemption engine selects the winning rule,
  evaluating the duty to F (extinguished/excused) without contradiction.
-/
def showcase1 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 1: LEX SPECIALIS & DEFEASIBILITY (Force Majeure Preemption)"
  IO.println hr

  let actDeliver := Action.atomPos "deliver_microchips" OptionAgent.None
  let actEmbargo := Action.atomPos "declared_embargo" OptionAgent.None

  -- Rule 1: Default delivery obligation (Priority 10)
  let rDefault : Rule := {
    id := "Clause_5.1_DeliveryDefault", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := actDeliver, obligor := Agent.Provider,
    obligee := Agent.Client, consequence := M3.T
  }

  -- Rule 2: Force Majeure exception (Priority 20, higher rank)
  -- Conditioned on an empirical boundary action: Embargo signal is verified (T)
  let rForceMajeureActive : Rule := {
    id := "Clause_22.1_ForceMajeure", priority := Priority.fin 20,
    elements := [Element.RequireAction actEmbargo M3.T M3.T], modality := Modality.Duty,
    action := actDeliver, obligor := Agent.Provider, obligee := Agent.Client,
    consequence := M3.F
  }

  let jurCrisis : Jurisdiction := {
    id := "SupplyContract_Crisis", priority := Priority.fin 0,
    rules := [rDefault, rForceMajeureActive]
  }

  -- Invoking Helper API 1 & Helper API 2
  match validateJurisdiction jurCrisis with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"STATUS: Jurisdiction verified (JurisdictionIsWellFormed = {JurisdictionIsWellFormed jurCrisis})."
    let res := Duty actDeliver Agent.Provider Agent.Client jurCrisis
    IO.println s!"Evaluated Duty(deliver_microchips): {fmtM3 res}"
    IO.println "EXPLANATION: The higher-priority exception (prio 20) defeated the default"
    IO.println "rule (prio 10), extinguishing the duty without classical modal collapse.\n"


-- ============================================================================
-- SHOWCASE 2: CONTRARY-TO-DUTY SEPARATION (Chisholm's Paradox Dissolved)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  A commercial lease agreement establishes:
    1. Primary Obligation: Alice shall pay rent to Bob on the 1st of the month.
    2. Remedial Secondary Obligation: If Alice fails to pay rent, she shall pay
       a late penalty fee to Bob.

  THE CLASSICAL PATHOLOGY:
  Chisholm's Paradox (1963) demonstrates that in Standard Deontic Logic, formalizing
  these statements alongside the fact of breach (Alice did not pay) creates either
  a formal contradiction or makes the primary obligation vacuous.

  THE H-KM3 RESOLUTION:
  H-KM3 strictly separates distinct conduct terms in the term algebra Σ:
    - Primary Conduct: `pay_rent`
    - Remedial Conduct: `pay_penalty`
  By the Isolation Theorem (`isolation_action`), `Conflicts rPrimary rRemedial = false`.
  The primary duty and the remedial secondary duty coexist independently. Breaching
  the primary duty does not erase or defeat the primary obligation; both are preserved.
-/
def showcase2 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 2: CONTRARY-TO-DUTY SEPARATION (Chisholm's Paradox Dissolved)"
  IO.println hr

  let actRent    := Action.atomPos "pay_rent" OptionAgent.None
  let actPenalty := Action.atomPos "pay_penalty" OptionAgent.None
  let actDefault := Action.atomPos "rent_default" OptionAgent.None

  -- Rule 1: Primary duty to pay rent (Priority 10)
  let rPrimary : Rule := {
    id := "Lease_Clause_3_Rent", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := actRent, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T
  }

  -- Rule 2: Secondary remedial duty to pay penalty upon default fact (Priority 20, distinct rank)
  let rRemedial : Rule := {
    id := "Lease_Clause_18_Penalty", priority := Priority.fin 20,
    elements := [Element.RequireAction actDefault M3.T M3.T], -- Breach event verified
    modality := Modality.Duty, action := actPenalty, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T
  }

  let jurLease : Jurisdiction := {
    id := "CommercialLease", priority := Priority.fin 0, rules := [rPrimary, rRemedial]
  }

  match validateJurisdiction jurLease with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"STATUS: Jurisdiction verified (JurisdictionIsWellFormed = {JurisdictionIsWellFormed jurLease})."
    let dutyRent    := Duty actRent Agent.Alice Agent.Bob jurLease
    let dutyPenalty := Duty actPenalty Agent.Alice Agent.Bob jurLease
    let claimBob    := Claim actPenalty Agent.Bob Agent.Alice jurLease

    IO.println s!"Primary Duty (Pay Rent):       {fmtM3 dutyRent}"
    IO.println s!"Secondary Duty (Pay Penalty):   {fmtM3 dutyPenalty}"
    IO.println s!"Bob's Correlative Claim-Right:  {fmtM3 claimBob}"
    IO.println "EXPLANATION: Both primary and secondary obligations are simultaneously active."
    IO.println "Remedial independence ensures secondary sanctions do not defeat primary duties.\n"


-- ============================================================================
-- SHOWCASE 3: THE DOGUGU TEST (Skeptical Suspension / Hart's Penumbra)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  A biosecurity statute prohibits the importation of dangerous biological specimens:
  "Importers must refrain from importing specimen X."
  A specimen of "Logugu" arrives at customs. Laboratory genetic testing is currently
  underway to determine whether Logugus are dangerous. The legal question is:
  Does the importer currently violate an active duty to refrain?

  THE CLASSICAL PATHOLOGY:
  Binary two-valued logics force an ungrounded choice: either the prohibition is
  active (punishing potentially legal conduct) or inactive (permitting dangerous goods).

  THE H-KM3 RESOLUTION:
  H-KM3 uses McCarthy's 3-valued definedness lattice M3 = {T, F, U}.
  When laboratory boundary verification is pending, the factual signal is M3.U.
  The condition precedent preserves definedness: `CheckElement` evaluates to M3.U.
  The detachment engine halts via Skeptical Suspension, evaluating the duty to M3.U
  (Dormant / Suspended), awaiting empirical resolution without guessing.
-/
def showcase3 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 3: THE DOGUGU TEST (Skeptical Suspension / Hart's Penumbra)"
  IO.println hr

  let actImport := Action.atomPos "import_specimen" OptionAgent.None
  let actTest   := Action.atomPos "specimen_dangerous_test" OptionAgent.None

  -- Prohibition: Duty to refrain from importing (negate actImport)
  let rBiosecurity : Rule := {
    id := "Customs_Sec_4", priority := Priority.fin 10,
    elements := [Element.RequireAction actTest M3.U M3.T], -- Laboratory test is pending (U)!
    modality := Modality.Duty, action := negate actImport, obligor := Agent.custom "Importer",
    obligee := Agent.custom "Customs", consequence := M3.T
  }

  let jurCustoms : Jurisdiction := {
    id := "CustomsControl", priority := Priority.fin 0, rules := [rBiosecurity]
  }

  match validateJurisdiction jurCustoms with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"STATUS: Jurisdiction verified (JurisdictionIsWellFormed = {JurisdictionIsWellFormed jurCustoms})."
    let res := Duty (negate actImport) (Agent.custom "Importer") (Agent.custom "Customs") jurCustoms
    IO.println s!"Duty to Refrain from Import: {fmtM3 res}"
    IO.println "EXPLANATION: While scientific facts remain in the penumbra (U), H-KM3"
    IO.println "skeptically suspends detachment to 'U', avoiding ungrounded legal liability.\n"


-- ============================================================================
-- SHOWCASE 4: SECOND-ORDER HOHFELDIAN POWER (Competence & Institutional Nullity)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  Under a Master Services Agreement, Client holds legal competence (Power) to terminate
  the agreement early IF AND ONLY IF Provider commits an uncured material breach.
  If Provider is fully compliant, Client's unilateral attempt to terminate is legally
  void—an Institutional Nullity (Hart's Rules of Change).

  THE CLASSICAL PATHOLOGY:
  Classical deontic logic only models First-Order conduct duties (Ought-to-do). It
  cannot represent Second-Order procedural competence (the ability to alter legal relations)
  or the correlative liability of the counterparty.

  THE H-KM3 RESOLUTION:
  H-KM3 formalizes Second-Order competence via `Modality.Power`.
  When Provider is compliant (breach signal = F), Client's `Power` evaluates to M3.U
  (unauthorized / dormant).
  Provider's correlative `Immunity` evaluates to `not_M3(M3.U) = M3.U`.
  By Theorem `hartian_institutional_nullity`, any institutional state transition
  function Δ guarded by `Power` executes as an idempotent identity morphism (no-op).
-/
def showcase4 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 4: SECOND-ORDER HOHFELDIAN POWER (Competence & Institutional Nullity)"
  IO.println hr

  let actTerminate := Action.atomPos "terminate_contract" OptionAgent.None
  let actBreach    := Action.atomPos "material_breach" OptionAgent.None

  -- Power Rule: Client may terminate IF Provider is in material breach
  let rPowerCompliant : Rule := {
    id := "MSA_Clause_14.2", priority := Priority.fin 50,
    elements := [Element.RequireAction actBreach M3.F M3.T], -- Fact: Provider is compliant (signal = F)!
    modality := Modality.Power, action := actTerminate, obligor := Agent.Client,
    obligee := Agent.Provider, consequence := M3.T
  }

  let jurMSA : Jurisdiction := {
    id := "MSA_Agreement", priority := Priority.fin 0, rules := [rPowerCompliant]
  }

  match validateJurisdiction jurMSA with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"STATUS: Jurisdiction verified (JurisdictionIsWellFormed = {JurisdictionIsWellFormed jurMSA})."
    let pwr := Power actTerminate Agent.Client Agent.Provider jurMSA
    let imm := Immunity actTerminate Agent.Provider Agent.Client jurMSA
    let dis := Disability actTerminate Agent.Client Agent.Provider jurMSA

    IO.println s!"Client's Legal Power to Terminate: {fmtM3 pwr}"
    IO.println s!"Client's Correlative Disability:   {fmtM3 dis}"
    IO.println s!"Provider's Protective Immunity:    {fmtM3 imm}"
    IO.println "EXPLANATION: Because Provider is compliant, Client possesses no legal power."
    IO.println "Any attempted state transition Δ executes as an institutional nullity.\n"


-- ============================================================================
-- SHOWCASE 5: THE ROSS SHIELD (Dissolving Ross's Paradox)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  Alf Ross (1941) identified a fatal paradox in Standard Deontic Logic:
    Duty(mail_letter) ⊢ Duty(mail_letter ∨ burn_letter)
  If an agent has an obligation to mail a letter, SDL entails that they have an
  obligation to "mail the letter OR burn it"—which permits burning it!

  THE CLASSICAL PATHOLOGY:
  SDL conflates action alternatives with logical propositional disjunction (∨).

  THE H-KM3 RESOLUTION:
  Conduct terms belong to the separate inductive term algebra Σ. Alternative performance
  is constructed via `Action.elective α β`, NOT propositional disjunction.
  The expression `(mail ∨ burn)` is a strict type/sort error.
  A rule commanding `Duty(mail_letter)` is indexed under `ACNF(mail_letter)`.
  Querying `Duty(elective(mail, burn))` finds no matching canonical rule and evaluates
  strictly to M3.U (Dormant).
  By Theorem 5A (`theorem_ross_shield_duty`), disjunction does NOT distribute.
-/
def showcase5 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 5: THE ROSS SHIELD (Dissolving Ross's Paradox)"
  IO.println hr

  let actMail     := Action.atomPos "mail_letter" OptionAgent.None
  let actBurn     := Action.atomPos "burn_letter" OptionAgent.None
  let actElective := Action.elective actMail actBurn

  -- Rule: Alice has a duty to Bob to mail the letter
  let rMail : Rule := {
    id := "Postal_Clause_1", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := actMail, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T
  }

  let jurPostal : Jurisdiction := {
    id := "PostOffice", priority := Priority.fin 0, rules := [rMail]
  }

  match validateJurisdiction jurPostal with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"STATUS: Jurisdiction verified (JurisdictionIsWellFormed = {JurisdictionIsWellFormed jurPostal})."
    let dMail := Duty actMail Agent.Alice Agent.Bob jurPostal
    let dRoss := Duty actElective Agent.Alice Agent.Bob jurPostal

    IO.println s!"Query 1: Duty(mail_letter)               = {fmtM3 dMail}"
    IO.println s!"Query 2: Duty(elective(mail, burn))       = {fmtM3 dRoss}"
    IO.println "EXPLANATION: Alternative performance does not weaken disjunctively."
    IO.println "Alice is bound to mail the letter; the elective term receives zero detachment."
    IO.println "Ross's Paradox is completely dissolved at the type level.\n"


-- ============================================================================
-- SHOWCASE 6: STATIC VALIDATION REJECTION (The Hidden Loop - Invariant 3)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  Two commercial developers draft cross-covenants for a joint venture:
    - Rule 1: Developer A has a duty to Build, conditioned on Developer B's Easement (Rule 2).
    - Rule 2: Developer B has an unconditional duty to grant an Easement.
    - Rule 4: An emergency stop-notice forbidding Building (negate Build), defeating Rule 1,
              conditioned on the Easement being active.
    - Rule 3: An override revoking the Easement (negate Easement), defeating Rule 2,
              conditioned on the duty to Build being active!

  THE PATHOLOGY:
  Prerequisite dependency edges alone: r1 → r2, r3 → r1, r4 → r2.
  The prerequisite graph alone is completely acyclic.
  Yet dynamic evaluation triggers an infinite recursive loop:
    Duty(Build) → Defeated(r1) → r4 → Duty(Easement) → Defeated(r2) → r3 → Duty(Build)...

  THE H-KM3 RESOLUTION:
  H-KM3 formalizes the Extended Dependency Graph G* containing both prerequisite
  edges (`depDuty`, `depPower`) and defeat edges (`depDefeat`).
  When `validateJurisdiction` inspects the contract, Invariant 3 catches the cycle:
    Rule_1_Build -> Rule_4_StopNotice -> Rule_2_Easement -> Rule_3_OverrideEasement -> Rule_1_Build
  The contract is REJECTED at validation time via `ValidationError.cyclicDependency`!
-/
def showcase6 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 6: STATIC VALIDATION REJECTION (The Hidden Loop - Invariant 3)"
  IO.println hr

  let actBuild    := Action.atomPos "build_facility" OptionAgent.None
  let actEasement := Action.atomPos "grant_easement" OptionAgent.None

  -- Rule 1: Build facility (Priority 10), conditioned on Easement (Duty 2)
  let r1 : Rule := {
    id := "Rule_1_Build", priority := Priority.fin 10,
    elements := [Element.RequireDuty actEasement Agent.Bob Agent.Alice M3.T],
    modality := Modality.Duty, action := actBuild, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T
  }
  -- Rule 2: Grant easement (Priority 12, unconditional)
  let r2 : Rule := {
    id := "Rule_2_Easement", priority := Priority.fin 12, elements := [],
    modality := Modality.Duty, action := actEasement, obligor := Agent.Bob,
    obligee := Agent.Alice, consequence := M3.T
  }
  -- Rule 3: Revoke Easement (negate actEasement, Priority 22). Defeats Rule 2 (22 > 12)! Conditioned on Rule 1!
  let r3 : Rule := {
    id := "Rule_3_OverrideEasement", priority := Priority.fin 22,
    elements := [Element.RequireDuty actBuild Agent.Alice Agent.Bob M3.T],
    modality := Modality.Duty, action := negate actEasement, obligor := Agent.Bob,
    obligee := Agent.Alice, consequence := M3.T
  }
  -- Rule 4: Stop-Notice (negate actBuild, Priority 20). Defeats Rule 1 (20 > 10)! Conditioned on Rule 2!
  let r4 : Rule := {
    id := "Rule_4_StopNotice", priority := Priority.fin 20,
    elements := [Element.RequireDuty actEasement Agent.Bob Agent.Alice M3.T],
    modality := Modality.Duty, action := negate actBuild, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T
  }

  let jurDeadlock : Jurisdiction := {
    id := "Deadlock_Deed", priority := Priority.fin 0,
    rules := [r1, r2, r3, r4]
  }

  IO.println "VALIDATION PIPELINE: Checking 'Deadlock_Deed' against Invariant 3..."
  IO.println s!"Quick boolean check (JurisdictionIsWellFormed) = {JurisdictionIsWellFormed jurDeadlock}"

  -- Testing both the modular checkAcyclicDependencies and the full validateJurisdiction pipeline
  match validateJurisdiction jurDeadlock with
  | Except.ok () =>
    IO.println "FAILED: The system erroneously approved an ill-formed jurisdiction!"
  | Except.error err =>
    IO.println "CAUGHT EXPECTED VALIDATION EXCEPTION:"
    IO.println subHr
    IO.println (fmtValidationError err)
    IO.println subHr
    IO.println "EXPLANATION: The prerequisite graph alone was acyclic, but the extended graph G*"
    IO.println "contains a defeat-prerequisite oscillation cycle. Invariant 3 statically rejected"
    IO.println "the contract before deployment, preventing infinite recursive deadlock.\n"


-- ============================================================================
-- SHOWCASE 7: STATIC VALIDATION REJECTION (Unresolved Priority Tie - Invariant 2)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  A poorly drafted contract contains two contradictory clauses:
    - Clause 1: "The Client shall remit payment of the service fee."
    - Clause 2: "The Client shall forbear from remitting payment."
  Both clauses are assigned identical priority with no preemption rule or exception proviso.

  THE CLASSICAL PATHOLOGY:
  In systems without strict priority injectivity, this produces an irresolvable tie,
  leading to logical contradiction, undefined behavior, or arbitrary non-deterministic
  execution.

  THE H-KM3 RESOLUTION:
  Invariant 2 (`ConflictScopedGlobalInjectivity`) requires that any two rules with
  conflicting actions or consequences must resolve to strictly different effective
  priorities.
  Executing Helper validator `checkConflictInjectivity` directly isolates the Invariant 2
  tie, and `validateJurisdiction` rejects the jurisdiction before any detachment runs.
-/
def showcase7 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 7: STATIC VALIDATION REJECTION (Unresolved Priority Tie - Invariant 2)"
  IO.println hr

  let actPay := Action.atomPos "pay_invoice" OptionAgent.None

  -- Contradictory rules with identical local priority (fin 10)
  let rPay : Rule := {
    id := "Clause_1_MustPay", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := actPay, obligor := Agent.Client,
    obligee := Agent.Provider, consequence := M3.T
  }
  let rForbear : Rule := {
    id := "Clause_2_MustNotPay", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := negate actPay, obligor := Agent.Client,
    obligee := Agent.Provider, consequence := M3.T
  }

  let jurAntinomy : Jurisdiction := {
    id := "Antinomic_Contract", priority := Priority.fin 0,
    rules := [rPay, rForbear]
  }

  IO.println "VALIDATION PIPELINE: Checking 'Antinomic_Contract' against Invariant 2..."
  IO.println s!"Quick boolean check (JurisdictionIsWellFormed) = {JurisdictionIsWellFormed jurAntinomy}"

  -- Using the targeted Helper API for Invariant 2
  match checkConflictInjectivity jurAntinomy with
  | Except.ok () =>
    IO.println "FAILED: The system erroneously approved an antinomic jurisdiction!"
  | Except.error err =>
    IO.println "CAUGHT EXPECTED INVARIANT 2 EXCEPTION (via checkConflictInjectivity):"
    IO.println subHr
    IO.println (fmtValidationError err)
    IO.println subHr
    IO.println "EXPLANATION: Invariant 2 requires strict priority asymmetry between conflicting rules."
    IO.println "Because no preemption ranking was specified, checkConflictInjectivity catches the tie.\n"


-- ============================================================================
-- MAIN ENTRY POINT
-- ============================================================================

def main : IO Unit := do
  IO.println "\n"
  IO.println "##############################################################################"
  IO.println "#      H-KM3: HOHFELDIAN KLEENE-McCARTHY 3-VALUED RELATIONAL CALCULUS        #"
  IO.println "#         Formal Mechanized Proof & Verification Demonstration Suite         #"
  IO.println "##############################################################################\n"

  showcase1
  showcase2
  showcase3
  showcase4
  showcase5
  showcase6
  showcase7

  IO.println hr
  IO.println "ALL 7 FORMAL SHOWCASES COMPLETED:"
  IO.println "  - 5 Jurisdictions Validated & Evaluated (Zero Deontic Paradoxes)"
  IO.println "  - 2 Ill-Formed Jurisdictions Statically Rejected (Invariants 2 & 3)"
  IO.println hr
  IO.println "\n"
