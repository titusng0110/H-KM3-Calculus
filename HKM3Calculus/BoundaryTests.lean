import HKM3Calculus

/-! Regression tests for binary snapshot boundaries and normative neutrality. -/

private def action : Action := .atomPos "observed" .None
private def emptyJurisdiction : Jurisdiction :=
  { id := "empty", priority := .fin 0, rules := [], observe := fun _ => false }

example : CheckElement (.RequireAction action true)
    { emptyJurisdiction with observe := fun _ => true } = .ok true := rfl
example : CheckElement (.RequireAction action false) emptyJurisdiction = .ok true := rfl
example : CheckElement (.RequireAction action false)
    { emptyJurisdiction with observe := fun _ => true } = .ok false := rfl
example : CheckElement (.RequireAction action true) emptyJurisdiction = .ok false := rfl
example : CheckElement (.RequireDuty action .Alice .Bob false) emptyJurisdiction = .ok true := rfl
example : CheckElement (.RequirePower action .Alice .Bob false) emptyJurisdiction = .ok true := rfl

-- These terms type-check only with binary signals, expectations, and consequences.
example : Element := .RequireDuty action .Alice .Bob false
example : Element := .RequirePower action .Alice .Bob true
example : Rule :=
  { id := "denial", priority := .negInf, elements := [], modality := .Duty
    action := action, obligor := .Alice, obligee := .Bob, consequence := false }

private def permissionRule : Rule :=
  { id := "permission", priority := .negInf, elements := [], modality := .Duty
    action := negate action, obligor := .Alice, obligee := .Bob, consequence := false }

private def prohibitionRule : Rule :=
  { id := "prohibition", priority := .fin 0, elements := [], modality := .Duty
    action := negate action, obligor := .Alice, obligee := .Bob, consequence := true }

private def permissionJurisdiction : Jurisdiction :=
  { id := "permission", priority := .fin 0, rules := [permissionRule], observe := fun _ => false }

private def overriddenJurisdiction : Jurisdiction :=
  { id := "overridden", priority := .fin 0, rules := [permissionRule, prohibitionRule],
    observe := fun _ => false }

example : Duty action .Alice .Bob emptyJurisdiction = .ok false := rfl
example : Claim action .Bob .Alice emptyJurisdiction = .ok false := rfl
example : Privilege action .Alice .Bob emptyJurisdiction = .ok false := rfl
example : NoRight action .Bob .Alice emptyJurisdiction = .ok false := rfl
example : Power action .Alice .Bob emptyJurisdiction = .ok false := rfl
example : Liability action .Bob .Alice emptyJurisdiction = .ok false := rfl
example : Immunity action .Bob .Alice emptyJurisdiction = .ok false := rfl
example : Disability action .Alice .Bob emptyJurisdiction = .ok false := rfl
example : Privilege action .Alice .Bob permissionJurisdiction = .ok true := rfl
example : Privilege action .Alice .Bob overriddenJurisdiction = .ok false := rfl

private def immunityRule : Rule :=
  { id := "immunity", priority := .negInf, elements := [], modality := .Power
    action := action, obligor := .Alice, obligee := .Bob, consequence := false }
private def immunityJurisdiction : Jurisdiction :=
  { id := "immunity", priority := .fin 0, rules := [immunityRule], observe := fun _ => false }

example : Power action .Alice .Bob immunityJurisdiction = .ok false := rfl
example : Immunity action .Bob .Alice immunityJurisdiction = .ok true := rfl
example : Disability action .Alice .Bob immunityJurisdiction = .ok true := rfl

private def dependentRule : Rule :=
  { id := "dependent", priority := .fin 1
    elements := [.RequirePower action .Alice .Bob false], modality := .Duty
    action := action, obligor := .Alice, obligee := .Bob, consequence := true }

private def dependentJurisdiction : Jurisdiction :=
  { id := "dependent", priority := .fin 0, rules := [dependentRule], observe := fun _ => false }

example : Duty action .Alice .Bob dependentJurisdiction = .ok true := rfl

private def trigger : Action := .atomPos "trigger" .None
private def conditionalRule : Rule :=
  { id := "conditional", priority := .fin 2
    elements := [.RequireAction trigger true], modality := .Duty
    action := action, obligor := .Alice, obligee := .Bob, consequence := true }

private def snapshotBefore : Jurisdiction :=
  { id := "before", priority := .fin 0, rules := [conditionalRule], observe := fun _ => false }
private def snapshotAfter : Jurisdiction :=
  { snapshotBefore with observe := fun act => act == trigger }

example : snapshotBefore.observe trigger = false := rfl
example : snapshotAfter.observe trigger = true := rfl
example : Duty action .Alice .Bob snapshotBefore = .ok false := rfl
example : Duty action .Alice .Bob snapshotAfter = .ok true := rfl
example : Privilege (.elective action trigger) .Alice .Bob permissionJurisdiction = .ok true := rfl
example : Privilege trigger .Alice .Bob permissionJurisdiction = .ok false := rfl

example (jur : Jurisdiction) :
    Duty (.joint action trigger) .Alice .Bob jur =
      (do let left ← Duty action .Alice .Bob jur
          let right ← Duty trigger .Alice .Bob jur
          pure (left && right)) :=
  theorem_duty_conjunction_product action trigger .Alice .Bob jur

example (jur : Jurisdiction) :
    Privilege (.elective action trigger) .Alice .Bob jur =
      (do let left ← Privilege action .Alice .Bob jur
          let right ← Privilege trigger .Alice .Bob jur
          pure (left || right)) :=
  privilege_elective_distribution action trigger .Alice .Bob jur

-- An affirmative denial of a duty does not conflict with the affirmative duty
-- to perform its dual action.
private def allowedDualRule : Rule :=
  { id := "dual", priority := .fin 1, elements := [], modality := .Duty
    action := action, obligor := .Alice, obligee := .Bob, consequence := true }

example : Conflicts permissionRule allowedDualRule = false := rfl

-- A cycle through a constituent of a joint prerequisite must be rejected.
private def cyclicRule : Rule :=
  { id := "cyclic", priority := .fin 1
    elements := [.RequireDuty (.joint action trigger) .Alice .Bob true]
    modality := .Duty, action := action, obligor := .Alice, obligee := .Bob
    consequence := true }

private def cyclicJurisdiction : Jurisdiction :=
  { id := "cyclic", priority := .fin 0, rules := [cyclicRule], observe := fun _ => false }

example : (validateJurisdiction cyclicJurisdiction).isOk = false := rfl
example : (Duty action .Alice .Bob cyclicJurisdiction).isOk = false := rfl

private def baseline : Rule :=
  { id := "baseline", priority := .fin 1, elements := [], modality := .Duty
    action := action, obligor := .Alice, obligee := .Bob, consequence := true }
private def exception : Rule :=
  { baseline with id := "exception", priority := .fin 2, consequence := false }
private def restoration : Rule :=
  { baseline with id := "restoration", priority := .fin 3 }
private def revivalSnapshot : Jurisdiction :=
  { id := "revival", priority := .fin 0, rules := [baseline, exception, restoration],
    observe := fun _ => false }

example : Duty action .Alice .Bob revivalSnapshot = .ok true := rfl

private def invalidPrioritySnapshot : Jurisdiction :=
  { revivalSnapshot with rules := [baseline, { exception with priority := .fin 1 }] }

example : (Duty action .Alice .Bob invalidPrioritySnapshot).isOk = false := rfl
example : (Duty (.joint action trigger) .Alice .Bob invalidPrioritySnapshot).isOk = false := rfl
