module HMC.Invariants
  ( validate
  , observe
  , prepare
  , EvaluationPlan(orderedRules, matchingInputs)
  , PlannedRule(..)
  , Defeat
  , validateRelationScope
  , normalizeAction
  , normalizeRelation
  , relationComponents
  ) where

import Control.Monad (unless, when)
import Data.Either (partitionEithers)
import Data.Foldable (traverse_)
import qualified Data.Foldable as Foldable
import Data.Graph (SCC(..), stronglyConnComp)
import Data.List (group, sort)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HMC.Syntax

normalizeAction :: Action -> Action
normalizeAction atom@(Atom _ _ _) = atom
normalizeAction (Joint left right) = combine Joint jointParts
  (normalizeAction left) (normalizeAction right)
normalizeAction (Elective left right) = combine Elective electiveParts
  (normalizeAction left) (normalizeAction right)
normalizeAction (Negate deed) = dual (normalizeAction deed)

-- The argument is normalized, with negation appearing only above atoms.
dual :: Action -> Action
dual atom@(Atom _ _ _) = Negate atom
dual (Negate atom) = atom
dual (Joint left right) = combine Elective electiveParts (dual left) (dual right)
dual (Elective left right) = combine Joint jointParts (dual left) (dual right)

jointParts, electiveParts :: Action -> [Action]
jointParts (Joint left right) = jointParts left ++ jointParts right
jointParts deed = [deed]
electiveParts (Elective left right) = electiveParts left ++ electiveParts right
electiveParts deed = [deed]

combine :: (Action -> Action -> Action) -> (Action -> [Action]) -> Action -> Action -> Action
combine constructor parts left right =
  -- Each side contributes at least one term.
  foldr1 constructor (Set.toAscList (Set.fromList (parts left ++ parts right)))

normalizeRelation :: JuralRelation -> JuralRelation
normalizeRelation relation = relation { action = normalizeAction (action relation) }

relationComponents :: JuralRelation -> [JuralRelation]
relationComponents relation
  | relationType canonical `elem` [Duty, Power] =
      [canonical { action = component } | component <- jointParts (action canonical)]
  | otherwise = [canonical]
  where
    canonical = normalizeRelation relation

atoms :: Action -> [Action]
atoms atom@(Atom _ _ _) = [atom]
atoms (Joint left right) = atoms left ++ atoms right
atoms (Elective left right) = atoms left ++ atoms right
atoms (Negate deed) = atoms deed

conditionReferences :: Element -> [Either Action JuralRelation]
conditionReferences Always = []
conditionReferences Never = []
conditionReferences (RequireAction deed) = map Left (atoms deed)
conditionReferences (RequireRelation relation) = [Right relation]
conditionReferences (And left right) = conditionReferences left ++ conditionReferences right
conditionReferences (Or left right) = conditionReferences left ++ conditionReferences right
conditionReferences (Not nested) = conditionReferences nested

data SourcedRule = SourcedRule
  { sourceRuleId :: RuleId
  , sourcePriority :: Priority
  , rule :: Rule
  , requiredAtoms :: [Action]
  , requiredRelations :: [JuralRelation]
  , declaredComponents :: [JuralRelation]
  }

-- Each defeat group lists incompatible positions and their potential
-- higher-precedence supporters. Empty support is allowed for positions
-- that the rule itself declares.
type Defeat = Map.Map JuralRelation (Set.Set RuleId)

data PlannedRule = PlannedRule
  { plannedId :: RuleId
  , plannedRule :: Rule
  , plannedComponents :: [JuralRelation]
  , plannedDefeats :: [Defeat]
  }

data EvaluationPlan = EvaluationPlan
  { orderedRules :: [PlannedRule]
  , matchingInputs :: Map.Map Action (Set.Set Action)
  }

validate :: Context -> Either ValidationError ()
validate context = () <$ prepare context

validateRelationScope :: Context -> JuralRelation -> Either ValidationError ()
validateRelationScope context relation = do
  requireJurisdiction context (jurisdiction relation)
  validateActionScope context (action relation)
  when (holder relation == anyone || counterparty relation == anyone)
    (Left (NonConcreteRelationParty relation))

-- | Add or replace a concrete observation in the snapshot.
observe :: Action -> Bool -> Context -> Either ValidationError Context
observe deed occurred context = do
  validateActionScope context deed
  validateObservationShape deed
  pure context { observations = Map.insert deed occurred (observations context) }

validateObservationShape :: Action -> Either ValidationError ()
validateObservationShape deed@(Atom _ actor _) =
  when (actor == anyone) (Left (NonConcreteObservation deed))
validateObservationShape deed = Left (NonAtomicObservation deed)

requireJurisdiction :: Context -> JurisdictionId -> Either ValidationError ()
requireJurisdiction context target =
  unless (Map.member target (jurisdictionRegistry context)) (Left (UnknownJurisdiction target))

validateActionScope :: Context -> Action -> Either ValidationError ()
validateActionScope context = traverse_ checkGrounding . atoms
  where
    checkGrounding (Atom _ _ grounding) =
      unless (grounding == world) (requireJurisdiction context grounding)
    checkGrounding _ = Right ()

prepare :: Context -> Either ValidationError EvaluationPlan
prepare context = do
  -- A. Scope and referential integrity.
  traverse_ checkRegistryEntry (Map.toAscList registry)
  traverse_ checkRuleScope sources
  traverse_ (validateActionScope context) (Map.keys observed)
  unless (null missing) (Left (MissingObservations missing))
  traverse_ checkRequiredRelations sources
  -- B. Observation boundary.
  traverse_ validateObservationShape (Map.keys observed)
  traverse_ checkContention sources
  -- C. Priority and graph invariants.
  traverse_ (Left . DuplicateJurisdictionPriority) (duplicate (map jurisdictionPriority authorities))
  traverse_ checkRulePriorities authorities
  order <- dependencyOrder dependencies
  -- D. Normative and action integrity.
  traverse_ checkIntegrity sources
  -- E. Authority.
  traverse_ checkAuthority sources
  pure EvaluationPlan
    { orderedRules = map (plans Map.!) order
    , matchingInputs = matches
    }
  where
    registry = jurisdictionRegistry context
    observed = observations context
    authorities = Map.elems registry
    sources =
      [ SourcedRule (jurisdictionId authority, rulePriority localRule)
          (jurisdictionPriority authority) localRule deeds relations declared
      | authority <- authorities
      , localRule <- Set.toAscList (rules authority)
      , let (deeds, relations) = partitionEithers (conditionReferences (condition localRule))
      , let declared = case conclusion localRule of
              Rel relation -> relationComponents relation
              Act _ -> []
      ]
    actionProducers = producerIndex
      [(deed, sourceRuleId source) | source <- sources, Act deed <- [conclusion (rule source)]]
    relationProducers = producerIndex
      [(position, sourceRuleId source) | source <- sources, position <- declaredComponents source]
    availableFacts = Map.keysSet observed `Set.union` Map.keysSet actionProducers
    deedIndex = Map.fromListWith Set.union
      [ ((name, grounding), Set.singleton fact)
      | fact@(Atom name _ grounding) <- Set.toList availableFacts
      ]
    inputAtoms = Set.fromList (concatMap requiredAtoms sources)
    candidates = Map.fromSet availableInputs inputAtoms
    missing = Map.keys (Map.filter Set.null candidates)
    matches = Map.mapWithKey (Set.filter . matchesActor) candidates
    -- A wildcard reads the feed for this deed and grounding. Actor
    -- filtering determines truth after the feed's presence is checked.
    availableInputs atom@(Atom name actor grounding)
      | actor == anyone = Map.findWithDefault Set.empty (name, grounding) deedIndex
      | Set.member atom availableFacts = Set.singleton atom
    availableInputs _ = Set.empty
    matchesActor (Atom _ actor _) (Atom _ actual _) = actual /= anyone && matchesAgent actor actual
    matchesActor _ _ = False

    checkRegistryEntry (key, authority) =
      unless (key == jurisdictionId authority) (Left (UnknownJurisdiction (jurisdictionId authority)))

    checkRuleScope source = do
      case conclusion (rule source) of
        Rel relation -> validateRelationScope context relation
        Act deed -> validateActionScope context deed
      traverse_ (validateActionScope context) (requiredAtoms source)
      traverse_ (validateRelationScope context) (requiredRelations source)

    checkRequiredRelations source = traverse_ check (requiredRelations source)
      where
        check relation = unless (all (`Map.member` relationProducers) (relationComponents relation))
          (Left (RequiringUndefinedRelation (sourceRuleId source) relation))

    checkContention source = case conclusion (rule source) of
      Act deed | Map.member deed observed -> Left (ContentiousObservation (sourceRuleId source) deed)
      _ -> Right ()

    checkRulePriorities authority = traverse_
      (Left . DuplicateRulePriority (jurisdictionId authority))
      (duplicate (map rulePriority (Set.toList (rules authority))))

    checkIntegrity source = case conclusion (rule source) of
      Rel relation | relationType relation == Duty ->
        let parts = Set.fromList (declaredComponents source)
        in when (any (`Set.isSubsetOf` parts) (concatMap incompatibilities parts))
             (Left (InconsistentDuties (sourceRuleId source)))
      Act (Atom _ _ _) -> Right ()
      Act deed -> Left (NonAtomicInstitutionalAction (sourceRuleId source) deed)
      _ -> Right ()

    checkAuthority source = case conclusion (rule source) of
      Act deed@(Atom _ actor grounding) ->
        when (actor == anyone || any (outsideAuthority (sourcePriority source)) [actor, grounding])
          (Left (UnauthorizedInstitutionalAction (sourceRuleId source) deed))
      _ -> Right ()

    outsideAuthority priority name = name == world ||
      maybe False ((> priority) . jurisdictionPriority) (Map.lookup name registry)

    precedence = Map.fromList
      [(sourceRuleId source, (sourcePriority source, rulePriority (rule source))) | source <- sources]
    outranks lower higher = precedence Map.! higher > precedence Map.! lower
    conflicts = conflictIndex (Map.keys relationProducers)
    plans = Map.fromList
      [ (ruleId, PlannedRule ruleId (rule source) (declaredComponents source)
          (possibleDefeats relationProducers conflicts (outranks ruleId) (declaredComponents source)))
      | source <- sources
      , let ruleId = sourceRuleId source
      ]
    dependencies = Map.fromList
      [ (ruleId, Set.unions (factProducers ++ normativeProducers ++ defeaters))
      | source <- sources
      , let ruleId = sourceRuleId source
      , let factProducers =
              [ producersFor actionProducers matched
              | required <- requiredAtoms source
              , matched <- Set.toList (Map.findWithDefault Set.empty required matches)
              ]
      , let normativeProducers = map (producersFor relationProducers)
              (concatMap relationComponents (requiredRelations source))
      , let defeaters = concatMap Map.elems (plannedDefeats (plans Map.! ruleId))
      ]

duplicate :: Ord a => [a] -> Maybe a
duplicate values = firstDuplicate (group (sort values))
  where
    firstDuplicate ((value : _ : _) : _) = Just value
    firstDuplicate (_ : rest) = firstDuplicate rest
    firstDuplicate [] = Nothing

producerIndex :: Ord key => [(key, RuleId)] -> Map.Map key (Set.Set RuleId)
producerIndex = Map.fromListWith Set.union . map (fmap Set.singleton)

producersFor :: Ord key => Map.Map key (Set.Set RuleId) -> key -> Set.Set RuleId
producersFor index key = Map.findWithDefault Set.empty key index

-- Each set is a minimal conflict specified by a legal position and its
-- opposite. An exact exclusion of a joint affirmative position conflicts
-- with the affirmative components together.
incompatibilities :: JuralRelation -> [Set.Set JuralRelation]
incompatibilities relation = case relationType relation of
  Duty -> [opposes (asDual Duty), opposes (asDual Privilege)]
  Privilege -> [opposes (asDual Duty)]
  Power -> [opposes (swapParties Immunity)]
  Immunity -> [opposes (swapParties Power)]
  where
    opposes opposite = Set.fromList (relation : relationComponents opposite)
    asDual kind = relation { relationType = kind, action = dual (action relation) }
    swapParties kind = relation
      { relationType = kind, holder = counterparty relation, counterparty = holder relation }

conflictIndex :: [JuralRelation] -> Map.Map JuralRelation (Set.Set (Set.Set JuralRelation))
conflictIndex positions = Map.fromListWith Set.union
  [ (member, Set.singleton conflict)
  | conflict <- Set.toList (Set.fromList (concatMap incompatibilities positions))
  , member <- Set.toList conflict
  ]

possibleDefeats
  :: Map.Map JuralRelation (Set.Set RuleId)
  -> Map.Map JuralRelation (Set.Set (Set.Set JuralRelation))
  -> (RuleId -> Bool)
  -> [JuralRelation]
  -> [Defeat]
possibleDefeats producers conflicts outranks declared = do
  conflict <- Set.toAscList $ Set.unions
    [Map.findWithDefault Set.empty component conflicts | component <- declared]
  let owned = Set.intersection conflict (Set.fromList declared)
      higher = Map.fromSet
        (\member -> if owned == Set.singleton member
          then Set.empty
          else Set.filter outranks (producersFor producers member))
        conflict
  -- A conflict can only defeat this rule if higher rules could fill every
  -- position the rule itself does not supply.
  [higher | all (not . Set.null) (Map.withoutKeys higher owned)]

dependencyOrder :: Map.Map RuleId (Set.Set RuleId) -> Either ValidationError [RuleId]
dependencyOrder dependencies = visit initialReady dependencies []
  where
    initialReady = Map.keysSet (Map.filter Set.null dependencies)
    dependents = Map.fromListWith Set.union
      [ (dependency, Set.singleton dependent)
      | (dependent, prerequisites) <- Map.toList dependencies
      , dependency <- Set.toList prerequisites
      ]

    visit ready pending ordered = case Set.minView ready of
      Just (current, rest) ->
        let children = Map.findWithDefault Set.empty current dependents
            (readyNext, pendingNext) =
              Foldable.foldl' (release current) (rest, Map.delete current pending) children
        in visit readyNext pendingNext (current : ordered)
      Nothing
        | Map.null pending -> Right (reverse ordered)
        | otherwise -> Left (CyclicDependencies (cycleMembers pending))

    release current (ready, pending) dependent = case Map.lookup dependent pending of
      Nothing -> (ready, pending)
      Just prerequisites ->
        let remaining = Set.delete current prerequisites
            readyNext = if Set.null remaining then Set.insert dependent ready else ready
        in (readyNext, Map.insert dependent remaining pending)

    cycleMembers pending = sort $ concat
      [ members
      | CyclicSCC members <- stronglyConnComp
          [(ruleId, ruleId, Set.toList edges) | (ruleId, edges) <- Map.toList pending]
      ]
