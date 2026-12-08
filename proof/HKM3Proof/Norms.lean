import HKM3Proof.Action

namespace HKM3

instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) where
  compare first second :=
    match compare first.1 second.1 with
    | .eq => compare first.2 second.2
    | other => other

inductive RelationKind where
  | conduct | competence
  deriving Repr, BEq, DecidableEq, ReflBEq, LawfulBEq

instance : Ord RelationKind where
  compare first second := match first, second with
    | .conduct, .conduct | .competence, .competence => .eq
    | .conduct, .competence => .lt
    | .competence, .conduct => .gt

structure RelationKey where
  relationKind : RelationKind
  relationAction : Action
  actingParty : Agent
  affectedParty : Agent
  relationJurisdiction : JurisdictionId
  deriving Repr, BEq, DecidableEq

/-- Lexicographic key ordering, matching the Haskell record-field order. -/
def compareRelationKey (first second : RelationKey) : Ordering :=
  (compare first.relationKind second.relationKind).then <|
  (compare first.relationAction second.relationAction).then <|
  (compare first.actingParty second.actingParty).then <|
  (compare first.affectedParty second.affectedParty).then <|
  compare first.relationJurisdiction second.relationJurisdiction

instance : Ord RelationKey where
  compare := compareRelationKey

structure NormativePosition where
  positionRelation : RelationKey
  isAffirmative : Bool
  deriving Repr, BEq, DecidableEq

def normalizeRelation (relation : JuralRelation) : NormativePosition :=
  let action := normalizeAction relation.action
  let position (kind : RelationKind) (act : Action) (actor affected : Agent) (affirmative : Bool) : NormativePosition :=
    ⟨⟨kind, act, actor, affected, relation.jurisdiction⟩, affirmative⟩
  match relation.relationType with
  | .duty => position .conduct action relation.holder relation.counterparty true
  | .privilege => position .conduct (negateAction action) relation.holder relation.counterparty false
  | .power => position .competence action relation.holder relation.counterparty true
  | .immunity => position .competence action relation.counterparty relation.holder false

abbrev RuleId := JurisdictionId × Priority

structure IndexedRule where
  ruleId : RuleId
  authorityPriority : Priority
  indexedRule : Rule
  deriving Repr, BEq, DecidableEq

def precedence (rule : IndexedRule) : Priority × Priority :=
  (rule.authorityPriority, rule.ruleId.2)

def higher (first second : IndexedRule) : Bool :=
  decide (first.authorityPriority > second.authorityPriority) ||
  (first.authorityPriority == second.authorityPriority && decide (first.ruleId.2 > second.ruleId.2))

def allRules (context : Context) : List IndexedRule :=
  context.jurisdictions.toList.flatMap fun (_, authority) =>
    authority.rules.toList.map fun rule => ⟨(authority.jurisdictionId, rule.rulePriority), authority.jurisdictionPriority, rule⟩

def rulePosition (rule : IndexedRule) : NormativePosition := normalizeRelation rule.indexedRule.conclusion

def positionCoversRelation (requested : RelationKey) (position : NormativePosition) : Bool :=
  let actual := position.positionRelation
  requested.relationKind == actual.relationKind && requested.actingParty == actual.actingParty &&
  requested.affectedParty == actual.affectedParty && requested.relationJurisdiction == actual.relationJurisdiction &&
  (if position.isAffirmative then (jointComponents actual.relationAction).contains requested.relationAction
   else requested.relationAction == actual.relationAction)

def coveredActions (position : NormativePosition) : List Action :=
  if position.isAffirmative then jointComponents position.positionRelation.relationAction
  else [position.positionRelation.relationAction]

def conflictScope (requestedAction : Action) (lowerPosition higherPosition : NormativePosition) : Option Action :=
  let requested := { lowerPosition.positionRelation with relationAction := requestedAction }
  let oppositeAction := negateAction requestedAction
  if !positionCoversRelation requested lowerPosition then none
  else if lowerPosition.isAffirmative != higherPosition.isAffirmative && positionCoversRelation requested higherPosition then some requestedAction
  else if requested.relationKind == .conduct && lowerPosition.isAffirmative && higherPosition.isAffirmative &&
      positionCoversRelation { requested with relationAction := oppositeAction } higherPosition then some oppositeAction
  else none

def rulesConflict (first second : Rule) : Bool :=
  let firstPosition := normalizeRelation first.conclusion
  let secondPosition := normalizeRelation second.conclusion
  (coveredActions firstPosition).any fun action => (conflictScope action firstPosition secondPosition).isSome

def queryActions : Action → List Action
  | action@(.joint _ _) => action :: jointComponents action
  | action => [action]

def jointExclusionComponents (rule : IndexedRule) : List (RelationKey × List Action) :=
  let position := rulePosition rule
  let relation := position.positionRelation
  if !position.isAffirmative then
    match relation.relationAction with
    | action@(.joint _ _) => [(relation, jointComponents action)]
    | _ => []
  else if relation.relationKind == .conduct then
    (coveredActions position).filterMap fun component =>
      let excluded := negateAction component
      match excluded with
      | .joint _ _ => some ({ relation with relationAction := component }, jointComponents excluded)
      | _ => none
  else []

def ruleConcludesAffirmativeComponent (excluded : RelationKey) (component : Action) (rule : IndexedRule) : Bool :=
  let position := rulePosition rule
  position.isAffirmative && positionCoversRelation { excluded with relationAction := component } position

def allComponentsHavePotentialSupport (excluded : RelationKey) (components : List Action) (rules : List IndexedRule) : Bool :=
  components.all fun component => rules.any (ruleConcludesAffirmativeComponent excluded component)

end HKM3
