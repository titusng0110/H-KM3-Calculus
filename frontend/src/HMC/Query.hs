module HMC.Query
  ( observe
  , queryAll
  , query
  ) where

import qualified Data.Foldable as Foldable
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HMC.Invariants
import HMC.Syntax

-- | Return every defined canonical relation component with status T, D, or N.
queryAll :: Context -> Either ValidationError LegalState
queryAll context = positionStates . evaluatePlan (observations context) <$> prepare context

-- | Return the TDNU status of a single canonical relation component.
query :: Context -> JuralRelation -> Either ValidationError TDNU
query context relation = do
  plan <- prepare context
  validateRelationScope context relation
  case relationComponents relation of
    [component] -> Right (componentStatus (evaluatePlan (observations context) plan) component)
    _ -> Left (NonAtomicQuery relation)

data Evaluation = Evaluation
  { positionStates :: !LegalState
  , institutionalActions :: !(Set.Set Action)
  , effectivePositions :: !(Set.Set (RuleId, JuralRelation))
  }

evaluatePlan :: Map.Map Action Bool -> EvaluationPlan -> Evaluation
evaluatePlan observed plan =
  Foldable.foldl' (evaluateRule observed (matchingInputs plan)) initial (orderedRules plan)
  where
    initial = Evaluation Map.empty Set.empty Set.empty

evaluateRule :: Map.Map Action Bool -> Map.Map Action (Set.Set Action) -> Evaluation -> PlannedRule -> Evaluation
evaluateRule observed inputs evaluation planned = case conclusion authorityRule of
  Act deed
    | triggered -> evaluation
        { institutionalActions = Set.insert deed (institutionalActions evaluation) }
    | otherwise -> evaluation
  Rel _ -> evaluation
    { positionStates = Foldable.foldl' record (positionStates evaluation) outcomes
    , effectivePositions = Foldable.foldl' recordEffective (effectivePositions evaluation) outcomes
    }
  where
    authorityRule = plannedRule planned
    triggered = evaluateCondition (inputOccurred observed inputs evaluation)
      evaluation (condition authorityRule)
    declared = plannedComponents planned
    defeated = defeatedComponents (effectivePositions evaluation) planned
    outcomes = [(position, outcome position) | position <- declared]

    outcome position
      | not triggered = N
      | Set.member position defeated = D
      | otherwise = T

    record states (position, outcomeStatus) =
      let previousStatus = Map.findWithDefault U position states
          combinedStatus = combineSupportStatuses previousStatus outcomeStatus
      in Map.insert position combinedStatus states

    recordEffective effective (position, T) = Set.insert (plannedId planned, position) effective
    recordEffective effective _ = effective

-- Multiple rules can support the same position. Use the strongest outcome
-- supplied by either rule, starting with active support.
combineSupportStatuses :: TDNU -> TDNU -> TDNU
combineSupportStatuses previous incoming
  | previous == T || incoming == T = T
  | previous == D || incoming == D = D
  | previous == N || incoming == N = N
  | otherwise = U

inputOccurred :: Map.Map Action Bool -> Map.Map Action (Set.Set Action) -> Evaluation -> Action -> Bool
inputOccurred observed inputs evaluated patternDeed =
  any occurred (Map.findWithDefault Set.empty patternDeed inputs)
  where
    occurred deed =
      Map.findWithDefault False deed observed || Set.member deed (institutionalActions evaluated)

defeatedComponents :: Set.Set (RuleId, JuralRelation) -> PlannedRule -> Set.Set JuralRelation
defeatedComponents effective planned = Set.union singles ties
  where
    owned = Set.fromList (plannedComponents planned)
    remaining groups = Map.keysSet (Map.filterWithKey lacksHigherSupport groups)
    lacksHigherSupport position = not . any (\ruleId -> Set.member (ruleId, position) effective)
    fillable = filter (`Set.isSubsetOf` owned) (map remaining (plannedDefeats planned))

    -- A singleton is the uniquely weakest position in its conflict.
    singles = Set.unions (filter ((== 1) . Set.size) fillable)

    -- Positions tied at this precedence come from the same rule. The
    -- remaining tied positions fall together if the conflict still applies.
    ties = Set.unions
      [positions | positions <- fillable, Set.size positions > 1, Set.disjoint positions singles]

componentStatus :: Evaluation -> JuralRelation -> TDNU
componentStatus evaluated component = Map.findWithDefault U component (positionStates evaluated)

relationStatus :: Evaluation -> JuralRelation -> TDNU
relationStatus evaluated = foldr (andTDNU . componentStatus evaluated) T . relationComponents

actionOccurred :: (Action -> Bool) -> Action -> Bool
actionOccurred atomOccurred = occurred
  where
    occurred atom@(Atom _ _ _) = atomOccurred atom
    occurred (Joint left right) = occurred left && occurred right
    occurred (Elective left right) = occurred left || occurred right
    occurred (Negate deed) = not (occurred deed)

evaluateCondition :: (Action -> Bool) -> Evaluation -> Element -> Bool
evaluateCondition atomOccurred evaluated = holds
  where
    holds Always = True
    holds Never = False
    holds (RequireAction deed) = actionOccurred atomOccurred deed
    holds (RequireRelation relation) = relationStatus evaluated relation == T
    holds (And left right) = holds left && holds right
    holds (Or left right) = holds left || holds right
    holds (Not nested) = not (holds nested)
