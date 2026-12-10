module RandomScenarios (Scenario(..), randomScenarios) where

import Control.Monad (replicateM)
import Data.Bits (shiftR, xor)
import Data.List.NonEmpty (NonEmpty(..))
import qualified Data.List.NonEmpty as NonEmpty
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Word (Word64)
import HMC.Syntax

data Scenario = Scenario String Context [(Action, Bool)] [JuralRelation]

newtype Gen a = Gen { runGen :: Word64 -> (a, Word64) }

instance Functor Gen where
  fmap transform generator = Gen $ \seed ->
    let (value, next) = runGen generator seed in (transform value, next)

instance Applicative Gen where
  pure value = Gen (\seed -> (value, seed))
  functions <*> arguments = Gen $ \seed ->
    let (function, next) = runGen functions seed
        (argument, remaining) = runGen arguments next
    in (function argument, remaining)

instance Monad Gen where
  generator >>= continue = Gen $ \seed ->
    let (value, next) = runGen generator seed in runGen (continue value) next

-- SplitMix64 with a portable, explicit 64-bit seed.
nextWord :: Gen Word64
nextWord = Gen $ \seed ->
  let next = seed + 0x9e3779b97f4a7c15
      first = (next `xor` (next `shiftR` 30)) * 0xbf58476d1ce4e5b9
      second = (first `xor` (first `shiftR` 27)) * 0x94d049bb133111eb
  in (second `xor` (second `shiftR` 31), next)

between :: Int -> Int -> Gen Int
between low high = do
  word <- nextWord
  pure (low + fromIntegral (word `mod` fromIntegral (high - low + 1)))

pick :: NonEmpty a -> Gen a
pick choices = do
  offset <- between 0 (NonEmpty.length choices - 1)
  pure (NonEmpty.toList choices !! offset)

chooseOr :: Gen a -> [a] -> Gen a
chooseOr fallback [] = fallback
chooseOr _ (first : rest) = pick (first :| rest)

chance :: Int -> Gen Bool
chance percent = (< percent) <$> between 0 99

randomList :: Int -> Int -> Gen a -> Gen [a]
randomList low high generator = do
  count <- between low high
  replicateM count generator

names :: NonEmpty String
names = "ship" :| ["pay", "record", "resume", "exercise", "inspect"]

people :: NonEmpty Agent
people = "seller" :| ["buyer", "carrier", "clerk"]

data Domain = Domain
  { targets :: NonEmpty JurisdictionId
  , actors :: NonEmpty Agent
  , parties :: NonEmpty Agent
  }

atom :: Domain -> Gen Action
atom domain = Atom <$> pick names <*> pick (actors domain) <*> pick (world :| NonEmpty.toList (targets domain))

compoundAction :: Domain -> Int -> Gen Action
compoundAction domain depth
  | depth == 0 = atom domain
  | otherwise = do
      kind <- between 0 5
      let nested = compoundAction domain (depth - 1)
      case kind of
        0 -> Joint <$> nested <*> nested
        1 -> Elective <$> nested <*> nested
        2 -> Negate <$> nested
        _ -> atom domain

relation :: Domain -> Gen JuralRelation
relation domain = JuralRelation <$> pick (Duty :| [Privilege, Power, Immunity])
  <*> compoundAction domain 2 <*> pick (parties domain) <*> pick (parties domain) <*> pick (targets domain)

element :: Domain -> Gen Element -> Int -> Gen Element
element domain relationInput depth = do
  kind <- between 0 (if depth == 0 then 3 else 6)
  let nested = element domain relationInput (depth - 1)
  case kind of
    0 -> pure Always
    1 -> pure Never
    2 -> RequireAction <$> compoundAction domain 2
    3 -> relationInput
    4 -> And <$> nested <*> nested
    5 -> Or <$> nested <*> nested
    _ -> Not <$> nested

genObservation :: Domain -> Gen (Action, Bool)
genObservation domain = (,) <$> atom domain <*> chance 50

rawScenario :: Gen Scenario
rawScenario = do
  authorityCount <- between 0 4
  let keys = take authorityCount ["county", "province", "court", "market"]
      registered = "unlisted" :| keys
      possibleAgents = people <> (world :| anyone : keys)
      domain = Domain registered possibleAgents possibleAgents
      rule = do
        rank <- toInteger <$> between (-5) 12
        precondition <- element domain (RequireRelation <$> relation domain) 2
        asAction <- chance 34
        result <- if asAction then Act <$> compoundAction domain 2 else Rel <$> relation domain
        pure (Rule rank precondition result)
  registry <- mapM (rawAuthority rule) keys
  observed <- randomList 0 8 (genObservation domain)
  updates <- randomList 0 5 $ (,) <$> compoundAction domain 1 <*> chance 50
  requested <- randomList 1 5 (relation domain)
  pure (Scenario "random-raw" (Context (Map.fromList registry) (Map.fromList observed)) updates requested)
  where
    rawAuthority rule key = do
      mismatched <- chance 8
      rank <- toInteger <$> between (-3) 8
      local <- randomList 0 6 rule
      let ident = if mismatched then key ++ "-mismatch" else key
      pure (key, Jurisdiction ident rank (Set.fromList local))

opposing :: JuralRelation -> JuralRelation
opposing position = case relationType position of
  Duty -> position { relationType = Privilege, action = Negate (action position) }
  Privilege -> position { relationType = Duty, action = Negate (action position) }
  Power -> swapped Immunity
  Immunity -> swapped Power
  where
    swapped kind = position { relationType = kind, holder = counterparty position,
                              counterparty = holder position }

groundedRules :: Domain -> [JurisdictionId] -> Int -> [JuralRelation] -> Gen [(JurisdictionId, Rule)]
groundedRules _ _ 0 _ = pure []
groundedRules domain authorities ordinal defined = do
  source <- chooseOr (pick (targets domain)) authorities
  let relationInput = case defined of
        [] -> pure Always
        first : rest -> RequireRelation <$> pick (first :| rest)
  prerequisite <- element domain relationInput 2
  generatesAction <- chance 25
  wantsOpposition <- chance 28
  sameSide <- chance 50
  winner <- chooseOr (relation domain) defined
  result <- if generatesAction
    then Act <$> (Atom <$> pick names <*> pick (source :| NonEmpty.toList people) <*> pure source)
    else Rel <$> if wantsOpposition && not (null defined)
      then pure (if sameSide then winner else opposing winner)
      else relation domain
  let nextDefined = case result of
        Rel position -> position : defined
        Act _ -> defined
      rule = Rule (toInteger ordinal - 5) prerequisite result
  subsequent <- groundedRules domain authorities (ordinal - 1) nextDefined
  pure ((source, rule) : subsequent)

conditionAtoms :: Element -> [Action]
conditionAtoms conditionValue = case conditionValue of
  RequireAction deed -> atomParts deed
  And first second -> conditionAtoms first ++ conditionAtoms second
  Or first second -> conditionAtoms first ++ conditionAtoms second
  Not nested -> conditionAtoms nested
  _ -> []
  where
    atomParts deed = case deed of
      atomic@Atom{} -> [atomic]
      Joint first second -> atomParts first ++ atomParts second
      Elective first second -> atomParts first ++ atomParts second
      Negate inner -> atomParts inner

groundedScenario :: Gen Scenario
groundedScenario = do
  authorityCount <- between 1 4
  ruleCount <- between 0 12
  let keys = take authorityCount ["county", "province", "court", "market"]
      domain = Domain ("county" :| drop 1 keys) (people <> (world :| anyone : keys)) people
  generated <- groundedRules domain keys ruleCount []
  let registry = Map.fromList
        [(key, Jurisdiction key rank (Set.fromList [local | (source, local) <- generated, source == key]))
        | (key, rank) <- zip keys [-10, 0, 10, 20]]
      conclusions = map (conclusion . snd) generated
      emissions = Set.fromList [deed | Act deed <- conclusions]
      defined = [position | Rel position <- conclusions]
      demand = Set.fromList (concatMap (conditionAtoms . condition . snd) generated)
  requiredObservations <- mapM provide (Set.toAscList demand)
  extra <- randomList 0 4 (genObservation domain)
  let known = filter (\(deed, _) -> Set.notMember deed emissions) (requiredObservations ++ extra)
  observedUpdates <- randomList 0 4 $ do
    deed <- chooseOr (Atom <$> pick names <*> pure "external-carrier" <*> pick (world :| keys)) (map fst known)
    (,) deed <$> chance 50
  requested <- randomList 1 5 $ do
    knownTarget <- chance 70
    if knownTarget then chooseOr (relation domain) defined else relation domain
  pure (Scenario "random-grounded" (Context registry (Map.fromList known)) observedUpdates requested)
  where
    provide (Atom name actor grounding) | actor == anyone = do
      natural <- chance 27
      value <- chance 50
      pure (Atom name (if natural then world else "external-carrier") grounding, value)
    provide deed = (,) deed <$> chance 50

randomScenarios :: Word64 -> [Scenario]
randomScenarios seed =
  let (scenario, next) = runGen chooseMode seed in scenario : randomScenarios next
  where
    chooseMode = do
      raw <- chance 42
      if raw then rawScenario else groundedScenario
