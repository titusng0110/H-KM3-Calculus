import HMCProof.Consistency
import Lean.Data.Json

open Lean
open HMC

private def fields (json : Json) : Except String (List Json) :=
  json.getArr?.map Array.toList

private def arr (values : List Json) : Json := .arr values.toArray

private def tag (index : Nat) (values : List Json) : Json := arr (toJson index :: values)

private partial def decodeAction (json : Json) : Except String Action := do
  match ← fields json with
  | [code, name, actor, grounding] =>
    if (← code.getNat?) = 0 then
      return .atom (← name.getStr?) (← actor.getStr?) (← grounding.getStr?)
    throw "expected an atom"
  | [code, left, right] =>
    match ← code.getNat? with
    | 1 => return .joint (← decodeAction left) (← decodeAction right)
    | 2 => return .elective (← decodeAction left) (← decodeAction right)
    | _ => throw "unknown binary action"
  | [code, action] =>
    if (← code.getNat?) = 3 then return .negate (← decodeAction action)
    throw "unknown unary action"
  | _ => throw "invalid action"

private def decodeKind : Nat → Except String HohfeldianType
  | 0 => .ok .duty
  | 1 => .ok .privilege
  | 2 => .ok .power
  | 3 => .ok .immunity
  | _ => .error "unknown relation type"

private def decodeRelation (json : Json) : Except String JuralRelation := do
  match ← fields json with
  | [kind, action, holder, counterparty, jurisdiction] =>
    return ⟨← decodeKind (← kind.getNat?), ← decodeAction action, ← holder.getStr?,
      ← counterparty.getStr?, ← jurisdiction.getStr?⟩
  | _ => throw "invalid relation"

private partial def decodeCondition (json : Json) : Except String Element := do
  match ← fields json with
  | [code] =>
    match ← code.getNat? with
    | 0 => return .always
    | 1 => return .never
    | _ => throw "unknown condition constant"
  | [code, arg] =>
    match ← code.getNat? with
    | 2 => return .requireAction (← decodeAction arg)
    | 3 => return .requireRelation (← decodeRelation arg)
    | 6 => return .not (← decodeCondition arg)
    | _ => throw "unknown unary condition"
  | [code, left, right] =>
    match ← code.getNat? with
    | 4 => return .and (← decodeCondition left) (← decodeCondition right)
    | 5 => return .or (← decodeCondition left) (← decodeCondition right)
    | _ => throw "unknown binary condition"
  | _ => throw "invalid condition"

private def decodeRule (json : Json) : Except String Rule := do
  match ← fields json with
  | [priority, condition, result] =>
    match ← fields result with
    | [code, arg] =>
      let conclusion ← match ← code.getNat? with
        | 0 => pure (Conclusion.rel (← decodeRelation arg))
        | 1 => pure (Conclusion.act (← decodeAction arg))
        | _ => throw "unknown conclusion"
      return ⟨← priority.getInt?, ← decodeCondition condition, conclusion⟩
    | _ => throw "invalid conclusion"
  | _ => throw "invalid rule"

private def decodeAuthority (json : Json) : Except String (JurisdictionId × Jurisdiction) := do
  match ← fields json with
  | [key, id, priority, rules] =>
    return (← key.getStr?, ⟨← id.getStr?, ← priority.getInt?, ← (← fields rules).mapM decodeRule⟩)
  | _ => throw "invalid registry entry"

private def decodeObservation (json : Json) : Except String (Action × Bool) := do
  match ← fields json with
  | [fact, value] => return (← decodeAction fact, ← value.getBool?)
  | _ => throw "invalid observation"

private def decodeContext (json : Json) : Except String Context := do
  match ← fields json with
  | [registry, observed] =>
    return ⟨← (← fields registry).mapM decodeAuthority, ← (← fields observed).mapM decodeObservation⟩
  | _ => throw "invalid context"

private def encodeAction : Action → Json
  | .atom name actor grounding => tag 0 [toJson name, toJson actor, toJson grounding]
  | .joint left right => tag 1 [encodeAction left, encodeAction right]
  | .elective left right => tag 2 [encodeAction left, encodeAction right]
  | .negate action => tag 3 [encodeAction action]

private def encodeKind : HohfeldianType → Nat
  | .duty => 0
  | .privilege => 1
  | .power => 2
  | .immunity => 3

private def encodeRelation (relation : JuralRelation) : Json :=
  arr [toJson (encodeKind relation.relationType), encodeAction relation.action,
    toJson relation.holder, toJson relation.counterparty, toJson relation.jurisdiction]

private def encodeRuleId (id : RuleId) : Json := arr [toJson id.1, toJson id.2]

private def encodeError : ValidationError → Json
  | .unknownJurisdiction target => tag 0 [toJson target]
  | .nonConcreteRelationParty relation => tag 1 [encodeRelation relation]
  | .missingObservations actions => tag 2 [arr (actions.map encodeAction)]
  | .requiringUndefinedRelation source relation => tag 3 [encodeRuleId source, encodeRelation relation]
  | .nonAtomicObservation action => tag 4 [encodeAction action]
  | .nonConcreteObservation action => tag 5 [encodeAction action]
  | .contentiousObservation source action => tag 6 [encodeRuleId source, encodeAction action]
  | .duplicateJurisdictionPriority priority => tag 7 [toJson priority]
  | .duplicateRulePriority source rank => tag 8 [toJson source, toJson rank]
  | .cyclicDependencies ids => tag 9 [arr (ids.map encodeRuleId)]
  | .inconsistentDuties source => tag 10 [encodeRuleId source]
  | .nonAtomicInstitutionalAction actionId action => tag 11 [encodeRuleId actionId, encodeAction action]
  | .unauthorizedInstitutionalAction source action => tag 12 [encodeRuleId source, encodeAction action]
  | .nonAtomicQuery relation => tag 13 [encodeRelation relation]

private def encodeStatus : TDNU → Json
  | .t => toJson (0 : Nat)
  | .d => toJson (1 : Nat)
  | .n => toJson (2 : Nat)
  | .u => toJson (3 : Nat)

private def encodeResult (encode : α → Json) : Except ValidationError α → Json
  | .error diagnostic => tag 0 [encodeError diagnostic]
  | .ok value => tag 1 [encode value]

private def encodeState (state : LegalState) : Json :=
  arr (state.map fun (relation, status) => arr [encodeRelation relation, encodeStatus status])

private def simulate (starting : Context) (updates : List (Action × Bool))
    (targets : List JuralRelation) : Except String (Json × Bool) := do
  match updates.foldlM (fun context (fact, occurred) => observe fact occurred context) starting with
  | .error error => return (tag 0 [encodeError error], false)
  | .ok context =>
    let state := queryAll context
    if let .ok legal := state then
      unless conflictFree (conflictGroups (sources context)) legal do
        throw "the legal snapshot activates all members of a conflict group"
    let encoded := tag 1
      [ arr (context.observations.ordered.map fun (action, value) => arr [encodeAction action, toJson value])
      , encodeResult encodeState state
      , arr (targets.map fun target => encodeResult encodeStatus (query context target)) ]
    return (encoded, match state with | .ok _ => true | .error _ => false)

private def checkLine (line : String) : Except String (Nat × String × Bool) := do
  match ← fields (← Json.parse line) with
  | [index, family, context, updates, targets, expected] =>
    let index ← index.getNat?
    let family ← family.getStr?
    let (actual, accepted) ← (simulate (← decodeContext context) (← (← fields updates).mapM decodeObservation)
      (← (← fields targets).mapM decodeRelation)).mapError fun message => s!"Case {index} ({family}): {message}"
    unless actual == expected do
      throw s!"Case {index} ({family}) disagreed\nHaskell: {expected.compress}\nLean:    {actual.compress}"
    return (index, family, accepted)
  | _ => throw "invalid conformance case"

def main (args : List String) : IO Unit := do
  let [countText] := args | throw (IO.userError "Supply a positive scenario count")
  let some expected := countText.toNat? | throw (IO.userError "Invalid scenario count")
  let input ← IO.getStdin
  let mut count := 0
  let mut families : Table String Nat := []
  let mut acceptedCount := 0
  let mut acceptedRandom := 0
  let mut randomCount := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match checkLine line with
    | .error description => throw (IO.userError description)
    | .ok (index, family, accepted) =>
      unless index = count do
        throw (IO.userError s!"Expected case number {count}, got {index}")
      count := count + 1
      families := families.put family ((families.lookup family).getD 0 + 1)
      if accepted then acceptedCount := acceptedCount + 1
      if family.startsWith "random-" then
        randomCount := randomCount + 1
        if accepted then acceptedRandom := acceptedRandom + 1
  unless count = expected ∧ expected > 0 do
    throw (IO.userError s!"Expected {expected} cases, checked {count}")
  IO.println s!"Matched {count} Haskell and Lean snapshots across {families.length} simulation families."
  IO.println s!"Checked conflict certificates on {acceptedCount} successful snapshots, including {acceptedRandom} of {randomCount} randomized inputs."
