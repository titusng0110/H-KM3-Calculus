module Main (main) where

import Control.Monad (foldM, forM_)
import Data.List (intercalate)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import Data.Word (Word64)
import HMC.Query (observe, query, queryAll)
import HMC.Syntax
import RandomScenarios (Scenario(..), randomScenarios)
import System.Environment (getArgs)
import Text.Read (readMaybe)

-- The fixture vocabulary uses printable ASCII, so Haskell's quoted
-- spelling of these strings is also a valid JSON string.
array :: [String] -> String
array values = "[" ++ intercalate "," values ++ "]"

tagged :: Int -> [String] -> String
tagged tag fields = array (show tag : fields)

boolean :: Bool -> String
boolean True = "true"
boolean False = "false"

wireAction :: Action -> String
wireAction deed = case deed of
  Atom name actor target -> tagged 0 [show name, show actor, show target]
  Joint left right -> tagged 1 [wireAction left, wireAction right]
  Elective left right -> tagged 2 [wireAction left, wireAction right]
  Negate nested -> tagged 3 [wireAction nested]

wireRelation :: JuralRelation -> String
wireRelation relation = array
  [ wireKind (relationType relation), wireAction (action relation)
  , show (holder relation), show (counterparty relation), show (jurisdiction relation) ]

wireKind :: HohfeldianType -> String
wireKind Duty = "0"
wireKind Privilege = "1"
wireKind Power = "2"
wireKind Immunity = "3"

wireCondition :: Element -> String
wireCondition element = case element of
  Always -> tagged 0 []
  Never -> tagged 1 []
  RequireAction deed -> tagged 2 [wireAction deed]
  RequireRelation relation -> tagged 3 [wireRelation relation]
  And left right -> tagged 4 [wireCondition left, wireCondition right]
  Or left right -> tagged 5 [wireCondition left, wireCondition right]
  Not nested -> tagged 6 [wireCondition nested]

wireRule :: Rule -> String
wireRule rule = array [show (rulePriority rule), wireCondition (condition rule), target]
  where
    target = case conclusion rule of
      Rel relation -> tagged 0 [wireRelation relation]
      Act deed -> tagged 1 [wireAction deed]

wireObservation :: (Action, Bool) -> String
wireObservation (deed, value) = array [wireAction deed, boolean value]

wireContext :: Context -> String
wireContext context = array
  [ array [array [show key, show (jurisdictionId authority), show (jurisdictionPriority authority),
                   array (map wireRule (Set.toAscList (rules authority)))]
          | (key, authority) <- Map.toAscList (jurisdictionRegistry context)]
  , array (map wireObservation (Map.toAscList (observations context)))
  ]

wireRuleId :: RuleId -> String
wireRuleId (source, priority) = array [show source, show priority]

wireError :: ValidationError -> String
wireError problem = case problem of
  UnknownJurisdiction target -> tagged 0 [show target]
  NonConcreteRelationParty relation -> tagged 1 [wireRelation relation]
  MissingObservations deeds -> tagged 2 [array (map wireAction deeds)]
  RequiringUndefinedRelation source relation -> tagged 3 [wireRuleId source, wireRelation relation]
  NonAtomicObservation deed -> tagged 4 [wireAction deed]
  NonConcreteObservation deed -> tagged 5 [wireAction deed]
  ContentiousObservation source deed -> tagged 6 [wireRuleId source, wireAction deed]
  DuplicateJurisdictionPriority priority -> tagged 7 [show priority]
  DuplicateRulePriority source priority -> tagged 8 [show source, show priority]
  CyclicDependencies sources -> tagged 9 [array (map wireRuleId sources)]
  InconsistentDuties source -> tagged 10 [wireRuleId source]
  NonAtomicInstitutionalAction source deed -> tagged 11 [wireRuleId source, wireAction deed]
  UnauthorizedInstitutionalAction source deed -> tagged 12 [wireRuleId source, wireAction deed]
  NonAtomicQuery relation -> tagged 13 [wireRelation relation]

wireResult :: (a -> String) -> Either ValidationError a -> String
wireResult encode = either (tagged 0 . pure . wireError) (tagged 1 . pure . encode)

wireStatus :: TDNU -> String
wireStatus T = "0"
wireStatus D = "1"
wireStatus N = "2"
wireStatus U = "3"

wireState :: LegalState -> String
wireState states = array [array [wireRelation position, wireStatus value]
                         | (position, value) <- Map.toAscList states]

render :: Int -> Scenario -> String
render index (Scenario family starting updates targets) = array
  [show index, show family, wireContext starting, array (map wireObservation updates),
   array (map wireRelation targets), result]
  where
    result = case foldM (\ctx (deed, value) -> observe deed value ctx) starting updates of
      Left problem -> tagged 0 [wireError problem]
      Right context -> tagged 1
        [ array (map wireObservation (Map.toAscList (observations context)))
        , wireResult wireState (queryAll context)
        , array [wireResult wireStatus (query context target) | target <- targets]
        ]

familyCount :: Int
familyCount = 24

scenario :: Int -> Scenario
scenario index = case index `mod` familyCount of
  0 -> basic "silence" [] [] [duty a, privilege (Negate a), immunity a]
  1 -> withUpdates "factual-compounds"
    [norm 1 (And (RequireAction (Joint a (Elective b c))) (Not (RequireAction (Negate a)))) (duty z)]
    [(a, on 0), (b, on 1), (c, on 2), (a, on 3)] [duty z]
  2 -> basic "institutional-chain"
    [Rule 3 (RequireAction notice) (Act decree), norm 2 (RequireAction decree) (duty b),
     Rule 10 (RequireAction a) (Act notice), norm 4 (RequireRelation (duty b)) (power c)]
    [(a, on 0)] [duty b, power c]
  3 -> withUpdates "wildcard-actor"
    [norm 1 (RequireAction pending) (duty b), norm 2 (Not (RequireAction pending)) (power c)]
    [(physical "FedEx", on 0), (physical world, on 1), (physical "carrier2", on 2)] [duty b, power c]
  4 -> basic "delegable-conduct" [norm 1 Always (duty pending)]
    [(physical "FedEx", on 0)] [duty pending, duty (physical "FedEx"), (duty pending) { holder = "FedEx" }]
  5 -> basic "direct-conflict-and-revival"
    [norm 1 (flag 0) (duty a), norm 2 (flag 1) (duty (Negate a)), norm 3 (flag 2) (privilege a),
     norm 4 (flag 3) (power a), norm 5 (flag 4) (immunity a)]
    [] [duty a, duty (Negate a), privilege a, power a, immunity a]
  6 -> basic "separate-joint-support"
    [norm 10 (flag 0) (duty a), norm 20 (flag 1) (duty b), norm 30 (flag 2) (duty c),
     norm (if on 3 then 15 else 35) (flag 4) (privilege (Negate (Joint a (Joint b c))))]
    [] [duty a, duty b, duty c, privilege (Negate (Joint a (Joint b c)))]
  7 -> basic "tied-joint-support"
    [norm 10 Always (duty (Joint a (Joint b c))), norm 20 (flag 0) (privilege (Negate (Joint a b))),
     norm 5 (flag 1) (duty a), norm 25 (flag 2) (privilege (Negate b))]
    [] [duty a, duty b, duty c, duty (Joint a b)]
  8 -> basic "joint-immunity"
    [norm 10 (flag 0) (immunity (Joint a b)), norm (if on 1 then 30 else 5) Always (power (Joint a b)),
     norm 15 (flag 2) (power a)] [] [immunity (Joint a b), power a, power b, immunity a]
  9 -> basic "ross-and-exact-denials"
    [norm 1 Always (power a), norm 2 (flag 0) (immunity (Elective b a)),
     norm 3 (flag 1) (privilege (Joint a b)), norm 4 (flag 2) (duty (Joint (Elective a b) c))]
    [] [power (Elective a b), privilege b, immunity (Elective a b), duty (Elective b a)]
  10 -> Scenario "cross-source-hierarchy"
    (contextWith
      [authority forum (if on 0 then 10 else 30) [norm 9999999999999999999999 Always (duty a)]
      ,authority court 20 [norm (-10000000000000000000000) (flag 1) (privilege (Negate a))]] [])
    [] [duty a, privilege (Negate a)]
  11 -> basic "shared-producers-or-contention"
    [Rule 1 (flag 0) (Act notice), Rule 2 (flag 1) (Act notice),
     norm 3 (RequireAction notice) (duty a)]
    (if on 2 then [(notice, on 3)] else []) [duty a]
  12 -> basic "missing-or-wildcard-coverage"
    [norm 1 (Or Always (RequireAction (Joint a pending))) (duty b)]
    ([(a, on 1) | on 0] ++ [(physical (if on 3 then world else buyer), on 4) | on 2]) [duty b]
  13 -> basic "phantom-or-joint-prerequisite"
    [norm 1 (flag 0) (duty a), norm 2 (flag 1)
      (if on 2 then duty b else (duty b) { holder = buyer }),
     norm 3 (RequireRelation (duty (if on 3 then Joint a b else a))) (power c)]
    [] [power c]
  14 -> basic "mixed-cycle"
    [Rule 1 (if on 0 then RequireRelation (duty a) else Always) (Act notice),
     norm 2 (RequireAction (if on 1 then Atom noticeName anyone forum else notice)) (duty a),
     norm 3 (RequireRelation (duty a)) (power b)] [] [power b]
  15 -> basic "cycle-with-defeat"
    [norm 1 Always (duty a),
     norm 2 (if on 0 then RequireRelation (duty a) else Never) (duty (Negate a)),
     norm 3 (flag 1) (privilege a)] [] [duty a, duty (Negate a)]
  16 -> withUpdates "observation-boundary" [] [(observation, on 2)] [duty a]
  17 -> Scenario "duplicate-priority"
    (contextWith [authority forum 10
      [norm 1 Always (duty a), norm (if on 1 then 1 else 2) Never (duty b)],
      authority court (if on 0 then 10 else 20) []] []) [] [duty a]
  18 -> basic "duty-or-action-integrity"
    [if on 0 then norm 1 (flag 1) (duty (Joint (Joint a b) (Elective (Negate b) (Negate a))))
     else Rule 1 (flag 1) (Act (if on 2 then Joint notice decree else notice))] [] [duty a]
  19 -> Scenario "authority"
    (contextWith [authority forum 10 [Rule 1 (flag 4) (Act deed)], authority court 20 []] [])
    [] [duty a]
  20 -> Scenario "jurisdiction-scope"
    starting [] [duty a, (duty a) { jurisdiction = "absent" }, (duty a) { holder = anyone }]
  21 -> basic "normalization-and-atomic-query"
    [norm 1 Always (duty syntaxVariant), norm 2 (flag 3) (power (Elective b a))]
    [] [duty a, duty (Joint a a), duty syntaxVariant, power (Elective a b)]
  22 -> basic "termination-guard"
    [norm 10 Always (duty a), norm 20 (And (RequireRelation (duty a))
      (And (RequireAction b) (RequireAction c))) (power z),
     norm 30 (RequireAction storm) (privilege (Negate a))]
    [(storm, on 0), (b, on 1), (c, on 2)] [duty a, power z]
  _ -> basic "overlapping-conflicts"
    [norm 10 (flag 0) (duty (Joint a (Joint b c))),
     norm 20 (flag 1) (privilege (Negate (Joint a b))),
     norm 30 (flag 2) (duty (Negate (Joint b c))),
     norm 40 (flag 3) (duty b), norm 50 (flag 4) (duty c),
     norm 60 (flag 5) (privilege (Negate c))] [] [duty a, duty b, duty c]
  where
    variant = index `div` familyCount
    suffix = show variant
    on n = odd (variant `div` (2 ^ (n :: Int)))
    flag n = if on n then Always else Never
    seller = "seller"
    buyer = "buyer"
    forum = "contract"
    court = "court"
    a = physical seller
    physical actor = Atom ("deliver" ++ suffix) actor world
    pending = physical anyone
    b = Atom "pack" seller world
    c = Atom "certify" seller world
    z = Atom ("cancel" ++ suffix) buyer forum
    storm = Atom "storm" world world
    noticeName = "notify" ++ suffix
    notice = Atom noticeName forum forum
    decree = Atom "file" forum forum
    duty actionValue = JuralRelation Duty actionValue seller buyer forum
    privilege actionValue = JuralRelation Privilege actionValue seller buyer forum
    power actionValue = JuralRelation Power actionValue seller buyer forum
    immunity actionValue = JuralRelation Immunity actionValue buyer seller forum
    norm priority prerequisite relation = Rule priority prerequisite (Rel relation)
    authority ident rank authorities = Jurisdiction ident rank (Set.fromList authorities)
    contextWith authorities observed =
      Context (Map.fromList [(jurisdictionId item, item) | item <- authorities]) (Map.fromList observed)
    context ruleset = contextWith [authority forum 10 ruleset]
    basic name ruleset observed targets = Scenario name (context ruleset observed) [] targets
    withUpdates name ruleset updates targets = Scenario name (context ruleset []) updates targets
    observation = case variant `mod` 4 of
      0 -> Joint a b
      1 -> pending
      2 -> Atom suffix seller "foreign"
      _ -> storm
    deed = case variant `mod` 8 of
      0 -> Atom suffix world forum
      1 -> Atom suffix seller world
      2 -> Atom suffix court forum
      3 -> Atom suffix seller court
      4 -> Atom suffix anyone forum
      5 -> Atom suffix forum forum
      6 -> Atom suffix seller forum
      _ -> Atom suffix seller "foreign"
    starting
      | on 0 = Context (Map.singleton forum (authority court 10 [])) Map.empty
      | on 1 = context [norm 1 Always ((duty a) { jurisdiction = "absent" })] []
      | otherwise = context [] []
    syntaxVariant = case variant `mod` 4 of
      0 -> Joint (Joint c b) (Joint a b)
      1 -> Negate (Elective (Negate a) (Negate b))
      2 -> Elective a a
      _ -> Negate (Negate (Joint a (Elective c b)))

main :: IO ()
main = do
  arguments <- getArgs
  (structuredCount, randomCount, seed) <- case arguments of
    [structured, random, seedText]
      | Just s <- readMaybe structured, Just r <- readMaybe random, Just startingSeed <- readMaybe seedText
      , s >= 0, r >= 0, s + r > 0
      , startingSeed >= 0, startingSeed <= toInteger (maxBound :: Word64) ->
          pure (s, r, fromInteger startingSeed)
    _ -> fail "Supply a structured count, random count and a 64-bit seed"
  forM_ [0 .. structuredCount - 1] $ \index -> putStrLn (render index (scenario index))
  forM_ (zip [structuredCount ..] (take randomCount (randomScenarios seed))) $ \(index, generated) ->
    putStrLn (render index generated)
