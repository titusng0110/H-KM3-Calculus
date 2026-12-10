import HMCProof.Logic
import HMCProof.Validation

namespace HMC

structure Contribution where
  ruleId : RuleId
  position : JuralRelation
  status : TDNU
  deriving Repr, DecidableEq

/-- The proof model keeps an ordered trace of rule contributions. The Haskell
    evaluator maintains the status map and the effective subset incrementally. -/
structure Evaluation where
  contributions : List Contribution := []
  emittedActions : List Action := []
  deriving Repr, DecidableEq

def statusFrom (position : JuralRelation) : List Contribution → TDNU
  | [] => .u
  | next :: rest =>
    if next.position = position then combineSupportStatuses next.status (statusFrom position rest)
    else statusFrom position rest

def ruleEffective (evaluated : Evaluation) (id : RuleId) (position : JuralRelation) : Bool :=
  evaluated.contributions.any fun entry =>
    decide (entry.ruleId = id ∧ entry.position = position ∧ entry.status = .t)

def actionInput (observed : Table Action Bool) (inputs : Table Action (List Action))
    (evaluated : Evaluation) (action : Action) : Bool :=
  ((inputs.lookup action).getD []).any fun fact =>
    (observed.lookup fact).getD false || evaluated.emittedActions.contains fact

def relationStatus (evaluated : Evaluation) (relation : JuralRelation) : TDNU :=
  (relationComponents relation).foldr
    (fun part joint => andTDNU (statusFrom part evaluated.contributions) joint) .t

def evaluateCondition (atomOccurred : Action → Bool) (evaluated : Evaluation) : Element → Bool
  | .always => true
  | .never => false
  | .requireAction action => actionOccurred atomOccurred action
  | .requireRelation relation => decide (relationStatus evaluated relation = .t)
  | .and left right => evaluateCondition atomOccurred evaluated left && evaluateCondition atomOccurred evaluated right
  | .or left right => evaluateCondition atomOccurred evaluated left || evaluateCondition atomOccurred evaluated right
  | .not condition => !evaluateCondition atomOccurred evaluated condition

def unfilled (evaluated : Evaluation) (defeat : Defeat) : List JuralRelation :=
  (defeat.filter fun (position, providers) =>
    !(providers.any fun id => ruleEffective evaluated id position)).map Prod.fst

def fillable (evaluated : Evaluation) (planned : PlannedRule) : List (List JuralRelation) :=
  let owned := planned.source.declaredComponents
  (planned.defeats.map (unfilled evaluated)).filter fun outstanding => outstanding.all owned.contains

/-- An individually defeated component can break a conflict before a tied
    group is considered. Otherwise all outstanding members of the tie fall. -/
def defeatSelection (conflicts : List (List JuralRelation)) : List JuralRelation :=
  let singles := (conflicts.filter fun group => decide (group.length = 1)).flatten
  let ties := (conflicts.filter fun group =>
    decide (group.length > 1) && !(group.any singles.contains)).flatten
  singles ++ ties

def defeatedComponents (evaluated : Evaluation) (planned : PlannedRule) : List JuralRelation :=
  defeatSelection (fillable evaluated planned)

def contributionStatus (triggered defeated : Bool) : TDNU :=
  if !triggered then .n else if defeated then .d else .t

def evaluateRule (observed : Table Action Bool) (inputs : Table Action (List Action))
    (evaluated : Evaluation) (planned : PlannedRule) : Evaluation :=
  let source := planned.source
  let triggered := evaluateCondition (actionInput observed inputs evaluated) evaluated source.rule.condition
  match source.rule.conclusion with
  | .act action =>
    if triggered then { evaluated with emittedActions := action :: evaluated.emittedActions }
    else evaluated
  | .rel _ =>
    let defeated := defeatedComponents evaluated planned
    let outcomes := source.declaredComponents.map fun position =>
      ⟨source.id, position, contributionStatus triggered (defeated.contains position)⟩
    { evaluated with contributions := outcomes ++ evaluated.contributions }

def evaluatePlan (observed : Table Action Bool) (plan : EvaluationPlan) : Evaluation :=
  plan.orderedRules.foldl (evaluateRule observed plan.matchingInputs) {}

def publicState (evaluated : Evaluation) : LegalState :=
  let positions := sortDistinct (evaluated.contributions.map Contribution.position)
  positions.filterMap fun position =>
    let state := statusFrom position evaluated.contributions
    if state = .u then none else some (position, state)

def queryAll (context : Context) : Except ValidationError LegalState := do
  let plan ← prepare context
  pure (publicState (evaluatePlan context.observations plan))

def atomicComponent (target : JuralRelation) : Except ValidationError JuralRelation :=
  match relationComponents target with
  | [component] => .ok component
  | _ => .error (.nonAtomicQuery target)

def query (context : Context) (target : JuralRelation) : Except ValidationError TDNU := do
  let state ← queryAll context
  validateRelationScope context target
  let component ← atomicComponent target
  pure ((state.lookup component).getD .u)

end HMC
