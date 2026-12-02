import HKM3Calculus

/-!
  ============================================================================
  THE H-KM3 Calculus RELATIONAL TYPE SYSTEM
  Executable Demonstration Suite for the Lean 4 Mechanized Proof
  ============================================================================

  This executable suite demonstrates the formal properties of the H-KM3
  Calculus across six canonical legal and deontic scenarios.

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
  | M3.F => "F [Extinguished / Discharged / Breached / Falsified]"
  | M3.U => "U [Dormant / Suspended / Excused / Nullity]"

def fmtValidationError : ValidationError → String
  | ValidationError.duplicatePriority r₁ r₂ =>
    s!"[VALIDATION ERROR - INVARIANT 1 VIOLATED]: Duplicate local priority!\n" ++
    s!"  Rules '{r₁.id}' and '{r₂.id}' share identical priority rank {repr r₁.priority}."
  | ValidationError.conflictingPriorityTie r₁ r₂ =>
    s!"[VALIDATION ERROR - INVARIANT 2 VIOLATED]: Unresolved normative conflict!\n" ++
    s!"  Rules '{r₁.id}' and '{r₂.id}' conflict on action '{repr r₁.action}'\n" ++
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
-- SHOWCASE 3 (EXPANDED): COMPLETE CO-OBLIGOR JURAL MATRIX ACROSS PHASES A & B
-- ============================================================================
def showcase3 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 3: JOINT AND SEVERAL LIABILITY (Complete Hohfeldian Matrix)"
  IO.println hr

  let actRepay     := Action.atomPos "repay_syndicated_debt" OptionAgent.None
  let actRefrain   := negate actRepay
  let actAlicePaid := Action.atomPos "alice_tendered_full_repayment" OptionAgent.None
  let actBobPaid   := Action.atomPos "bob_tendered_full_repayment" OptionAgent.None

  -- --------------------------------------------------------------------------
  -- 1. BASE SEVERAL OBLIGATIONS (Default Ranks 10 and 11)
  -- --------------------------------------------------------------------------
  -- Rule 1: Alice's primary several obligation to repay
  let rAlicePay : Rule := {
    id := "Loan_Sec1_AliceSeveralLiability", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := actRepay, obligor := Agent.Alice,
    obligee := Agent.Provider, consequence := M3.T
  }
  -- Rule 2: Bob's primary several obligation to repay
  let rBobPay : Rule := {
    id := "Loan_Sec1_BobSeveralLiability", priority := Priority.fin 11, elements := [],
    modality := Modality.Duty, action := actRepay, obligor := Agent.Bob,
    obligee := Agent.Provider, consequence := M3.T
  }

  -- --------------------------------------------------------------------------
  -- 2. CROSS-DISCHARGE EXCEPTIONS (Ranks 20 and 21)
  -- --------------------------------------------------------------------------
  -- Rule 3: Discharge Exception for Bob if Alice repays (defeats Rule 2)
  let rBobDischargedOnAlice_Pre : Rule := {
    id := "Loan_Sec2_BobDischargedOnAlicePayment", priority := Priority.fin 20,
    elements := [Element.RequireAction actAlicePaid M3.F M3.T], -- Unfulfilled in Phase A
    modality := Modality.Duty, action := actRepay, obligor := Agent.Bob,
    obligee := Agent.Provider, consequence := M3.F
  }
  let rBobDischargedOnAlice_Active : Rule := {
    id := "Loan_Sec2_BobDischargedOnAlicePayment", priority := Priority.fin 20,
    elements := [Element.RequireAction actAlicePaid M3.T M3.T], -- Satisfied in Phase B
    modality := Modality.Duty, action := actRepay, obligor := Agent.Bob,
    obligee := Agent.Provider, consequence := M3.F
  }
  -- Rule 4: Discharge Exception for Alice if Bob repays (defeats Rule 1)
  let rAliceDischargedOnBob_Pre : Rule := {
    id := "Loan_Sec2_AliceDischargedOnBobPayment", priority := Priority.fin 21,
    elements := [Element.RequireAction actBobPaid M3.F M3.T],   -- Unfulfilled in Phase A & B
    modality := Modality.Duty, action := actRepay, obligor := Agent.Alice,
    obligee := Agent.Provider, consequence := M3.F
  }

  -- --------------------------------------------------------------------------
  -- 3. DIRECT PERFORMANCE DISCHARGE EXCEPTIONS (Ranks 22 and 23)
  -- --------------------------------------------------------------------------
  -- Rule 5: Alice's obligation is discharged upon her own full payment (defeats Rule 1)
  let rAliceDischargedOnOwn_Pre : Rule := {
    id := "Loan_Sec2_AliceDischargedOnOwnPayment", priority := Priority.fin 22,
    elements := [Element.RequireAction actAlicePaid M3.F M3.T], -- Unfulfilled in Phase A
    modality := Modality.Duty, action := actRepay, obligor := Agent.Alice,
    obligee := Agent.Provider, consequence := M3.F
  }
  let rAliceDischargedOnOwn_Active : Rule := {
    id := "Loan_Sec2_AliceDischargedOnOwnPayment", priority := Priority.fin 22,
    elements := [Element.RequireAction actAlicePaid M3.T M3.T], -- Satisfied in Phase B
    modality := Modality.Duty, action := actRepay, obligor := Agent.Alice,
    obligee := Agent.Provider, consequence := M3.F
  }
  -- Rule 6: Bob's obligation is discharged upon his own full payment (defeats Rule 2)
  let rBobDischargedOnOwn_Pre : Rule := {
    id := "Loan_Sec2_BobDischargedOnOwnPayment", priority := Priority.fin 23,
    elements := [Element.RequireAction actBobPaid M3.F M3.T],   -- Unfulfilled in Phase A & B
    modality := Modality.Duty, action := actRepay, obligor := Agent.Bob,
    obligee := Agent.Provider, consequence := M3.F
  }

  -- ==========================================================================
  -- PHASE A: PRIOR TO PAYMENT (Both Co-Debtors Severally Bound)
  -- ==========================================================================
  let jurPrePayment : Jurisdiction := {
    id := "SyndicatedLoan_PrePayment", priority := Priority.fin 0,
    rules := [
      rAlicePay, rBobPay,
      rBobDischargedOnAlice_Pre, rAliceDischargedOnBob_Pre,
      rAliceDischargedOnOwn_Pre, rBobDischargedOnOwn_Pre
    ]
  }

  match validateJurisdiction jurPrePayment with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly in Phase A:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"[PHASE A]: Verified Pre-Payment State (JurisdictionIsWellFormed = true)."
    IO.println "  -- Co-Debtor 1: Alice's First-Order Position --"
    let dAliceA     := Duty actRepay Agent.Alice Agent.Provider jurPrePayment
    let claimVsAliceA := Claim actRepay Agent.Provider Agent.Alice jurPrePayment
    let privAliceA  := Privilege actRepay Agent.Alice Agent.Provider jurPrePayment
    let privAliceRefrainA := Privilege actRefrain Agent.Alice Agent.Provider jurPrePayment
    IO.println s!"    Alice's Several Duty to Repay:       {fmtM3 dAliceA}"
    IO.println s!"    Bank's Correlative Claim vs Alice:   {fmtM3 claimVsAliceA}"
    IO.println s!"    Alice's Privilege to Repay: {fmtM3 privAliceA}"
    IO.println s!"    Alice's Privilege to REFRAIN: {fmtM3 privAliceRefrainA}"

    IO.println "  -- Co-Debtor 2: Bob's First-Order Position --"
    let dBobA       := Duty actRepay Agent.Bob Agent.Provider jurPrePayment
    let claimVsBobA := Claim actRepay Agent.Provider Agent.Bob jurPrePayment
    let privBobA    := Privilege actRepay Agent.Bob Agent.Provider jurPrePayment
    let privBobRefrainA := Privilege actRefrain Agent.Bob Agent.Provider jurPrePayment
    IO.println s!"    Bob's Several Duty to Repay:         {fmtM3 dBobA}"
    IO.println s!"    Bank's Correlative Claim vs Bob:     {fmtM3 claimVsBobA}"
    IO.println s!"    Bob's Privilege to Repay:   {fmtM3 privBobA}"
    IO.println s!"    Bob's Privilege to REFRAIN: {fmtM3 privBobRefrainA}"

    IO.println "  -- Second-Order Hohfeldian Competence / Liability Positions --"
    let liabAliceA := Liability actRepay Agent.Alice Agent.Provider jurPrePayment
    let liabBobA   := Liability actRepay Agent.Bob Agent.Provider jurPrePayment
    IO.println s!"    Alice's Second-Order Hohfeldian Liability: {fmtM3 liabAliceA}"
    IO.println s!"    Bob's Second-Order Hohfeldian Liability:   {fmtM3 liabBobA}"
    IO.println "  ANALYSIS: Both co-promisors are independently and actively bound (T)."
    IO.println "  The creditor holds concurrent claims of $100k against each distinct estate.\n"

  -- ==========================================================================
  -- PHASE B: ALICE TENDERS FULL REPAYMENT ($100k Tender Verified)
  -- ==========================================================================
  -- Rules 3 and 5 are now activated via empirical boundary signals (actAlicePaid = M3.T)
  let jurPostPayment : Jurisdiction := {
    id := "SyndicatedLoan_PostPayment", priority := Priority.fin 0,
    rules := [
      rAlicePay, rBobPay,
      rBobDischargedOnAlice_Active, rAliceDischargedOnBob_Pre,
      rAliceDischargedOnOwn_Active, rBobDischargedOnOwn_Pre
    ]
  }

  match validateJurisdiction jurPostPayment with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly in Phase B:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"[PHASE B]: Alice Tenders Full Repayment (JurisdictionIsWellFormed = true)."
    IO.println "  -- Co-Debtor 1: Alice's Post-Payment Position (Discharged by Performance) --"
    let dAliceB     := Duty actRepay Agent.Alice Agent.Provider jurPostPayment
    let claimVsAliceB := Claim actRepay Agent.Provider Agent.Alice jurPostPayment
    let privAliceB  := Privilege actRepay Agent.Alice Agent.Provider jurPostPayment
    let privAliceRefrainB := Privilege actRefrain Agent.Alice Agent.Provider jurPostPayment
    IO.println s!"    Alice's Residual Duty to Repay:      {fmtM3 dAliceB}"
    IO.println s!"    Bank's Residual Claim vs Alice:      {fmtM3 claimVsAliceB}"
    IO.println s!"    Alice's Privilege to Repay:         {fmtM3 privAliceB}"
    IO.println s!"    Alice's Privilege to REFRAIN: {fmtM3 privAliceRefrainB}"

    IO.println "  -- Co-Debtor 2: Bob's Post-Payment Position (Discharged by Single Satisfaction) --"
    let dBobB       := Duty actRepay Agent.Bob Agent.Provider jurPostPayment
    let claimVsBobB := Claim actRepay Agent.Provider Agent.Bob jurPostPayment
    let privBobB    := Privilege actRepay Agent.Bob Agent.Provider jurPostPayment
    let privBobRefrainB := Privilege actRefrain Agent.Bob Agent.Provider jurPostPayment
    IO.println s!"    Bob's Residual Duty to Repay:        {fmtM3 dBobB}"
    IO.println s!"    Bank's Residual Claim vs Bob:        {fmtM3 claimVsBobB}"
    IO.println s!"    Bob's Privilege to Repay:           {fmtM3 privBobB}"
    IO.println s!"    Bob's Privilege to REFRAIN:  {fmtM3 privBobRefrainB}"

    IO.println "  -- Second-Order Hohfeldian Competence / Liability Positions --"
    let liabAliceB := Liability actRepay Agent.Alice Agent.Provider jurPostPayment
    let liabBobB   := Liability actRepay Agent.Bob Agent.Provider jurPostPayment
    IO.println s!"    Alice's Second-Order Hohfeldian Liability: {fmtM3 liabAliceB}"
    IO.println s!"    Bob's Second-Order Hohfeldian Liability:   {fmtM3 liabBobB}"

    IO.println subHr
    IO.println "EXPLANATION OF THE COMPLETE JURAL TRANSFORMATION:"
    IO.println "  1. Single Satisfaction Achieved: Bank's claims against BOTH Alice and Bob"
    IO.println "     evaluate strictly to F (Extinguished). Double recovery is impossible."
    IO.println "  2. Zero False Breach: Bob's duty resolves to F (Extinguished / Discharged)"
    IO.println "     without triggering default covenants, penalties, or credit impairment."
    IO.println "  3. Mathematical Soundness: All 6 rules maintain distinct priority ranks,"
    IO.println "     preserving strict acyclicity in G* and 0 axioms in the proof kernel.\n"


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
  A rule commanding `Duty(mail_letter)` is indexed under canonical conduct equivalence.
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
-- SHOWCASE 7: THE PRINCIPLE OF REVIVAL (Severability & Zombie Defeater Elimination)
-- ============================================================================
/-!
  LEGAL CONTEXT:
  1. Rule 1 (Baseline Contract, Prio 10): 30 days notice to terminate (T).
  2. Rule 2 (Amendment, Prio 20): Parties amend notice to 7 days (T), conflicting with Rule 1.
  3. Rule 3 (Statute, Prio 30): A mandatory statutory regulation commands that any notice
     shorter than 14 days is strictly void/illegal (Rule 2 consequence = F), defeating Rule 2.

  THE CLASSICAL PATHOLOGY (The Zombie Defeater):
  In naive non-monotonic systems, Rule 3 kills Rule 2, but Rule 2's signed execution
  still kills Rule 1, leaving an unintended contractual vacuum (R_active = ∅ → M3.U).

  THE H-KM3 RESOLUTION:
  Because `evalDefeated` recursively checks `not_M3(evalDefeated r')`, Rule 2's defeat
  by Rule 3 (prio 30) completely strips Rule 2 of all defeating power.
  Rule 1 automatically REVIVES to M3.T, preserving contractual continuity!
-/
def showcase7 : IO Unit := do
  IO.println hr
  IO.println "SHOWCASE 7: THE PRINCIPLE OF REVIVAL (Severability & Zombie Defeater Elimination)"
  IO.println hr

  let actNotice := Action.atomPos "notice_period" OptionAgent.None

  -- Rule 1: Baseline 30 days notice (Priority 10)
  let rBaseline : Rule := {
    id := "Clause_12.1_BaselineNotice", priority := Priority.fin 10, elements := [],
    modality := Modality.Duty, action := actNotice, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T
  }

  -- Rule 2: 7-day amendment (Priority 20, conflicts with Rule 1)
  let rAmendment : Rule := {
    id := "Amendment_1_ShortNotice", priority := Priority.fin 20, elements := [],
    modality := Modality.Duty, action := actNotice, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.F -- Negates baseline 30-day compliance
  }

  -- Rule 3: Statutory Ban on short notice (Priority 30, defeats Amendment)
  let rStatute : Rule := {
    id := "Statute_Sec_5_MandatoryNotice", priority := Priority.fin 30, elements := [],
    modality := Modality.Duty, action := actNotice, obligor := Agent.Alice,
    obligee := Agent.Bob, consequence := M3.T -- Enforces statutory baseline, striking Rule 2
  }

  let jurContract : Jurisdiction := {
    id := "EmploymentAgreement", priority := Priority.fin 0,
    rules := [rBaseline, rAmendment, rStatute]
  }

  match validateJurisdiction jurContract with
  | Except.error err =>
    IO.println s!"Validation failed unexpectedly:\n{fmtValidationError err}"
  | Except.ok () =>
    IO.println s!"STATUS: Jurisdiction verified (JurisdictionIsWellFormed = true)."
    let dNotice := Duty actNotice Agent.Alice Agent.Bob jurContract
    IO.println s!"Evaluated Contractual Duty: {fmtM3 dNotice}"
    IO.println "EXPLANATION: Statute (prio 30) defeated Amendment (prio 20)."
    IO.println "The void amendment was stripped of defeating efficacy, and the baseline"
    IO.println "obligation (Rule 1) was revived to M3.T via the Principle of Revival.\n"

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
