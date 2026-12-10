module Main where

import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HMC.Invariants (validate)
import HMC.Query (observe, queryAll, query)
import HMC.Syntax

main :: IO ()
main = do
  sequence_ [evaluationTests, actorTests, defeatTests, validationTests]
  putStrLn "All TDNU frontend tests passed."

check :: (Eq a, Show a) => String -> a -> a -> IO ()
check label expected actual
  | expected == actual = pure ()
  | otherwise = fail (label ++ "\nExpected " ++ show expected ++ "\nReceived " ++ show actual)

forum, superior :: JurisdictionId
forum = "contract"
superior = "court"

fixture :: [Rule] -> [(Action, Bool)] -> Context
fixture local observed = context [Jurisdiction forum 10 (Set.fromList local)] observed

context :: [Jurisdiction] -> [(Action, Bool)] -> Context
context authorities observed = Context
  (Map.fromList [(jurisdictionId authority, authority) | authority <- authorities])
  (Map.fromList observed)

a, b, c, notice, weather :: Action
a = Atom "deliver" "seller" world
b = Atom "pack" "seller" world
c = Atom "certify" "seller" world
notice = Atom "notify" forum forum
weather = Atom "storm" world world

position :: HohfeldianType -> Action -> JuralRelation
position kind deed = JuralRelation kind deed "seller" "buyer" forum

duty, privilege, power, immunity :: Action -> JuralRelation
duty = position Duty
privilege = position Privilege
power = position Power
immunity deed = JuralRelation Immunity deed "buyer" "seller" forum

norm :: Priority -> Element -> JuralRelation -> Rule
norm priority prerequisite = Rule priority prerequisite . Rel

checkStatus :: String -> Context -> JuralRelation -> TDNU -> IO ()
checkStatus label tick relation expected = check label (Right expected) (query tick relation)

evaluationTests :: IO ()
evaluationTests = do
  let bundle = duty (Joint (Joint c a) (Joint b a))
      tick = fixture [norm 1 Always (duty a), norm 2 Never (duty b)] []
  check "joint duty queries require an individual component" (Left (NonAtomicQuery bundle))
    (query tick bundle)
  checkStatus "ACI duplicate actions reduce to a single canonical component" tick (duty (Joint a a)) T
  checkStatus "dormant definition" tick (duty b) N
  checkStatus "undefined position" tick (duty c) U
  checkStatus "Ross Shield" tick (duty (Elective a b)) U
  let choice = Elective a b
      delegated = fixture [norm 1 Always (power (Joint c choice))] []
  checkStatus "power over a joint splits" delegated (power c) T
  checkStatus "nested elective stays whole" delegated (power choice) T
  checkStatus "nested elective does not imply its member" delegated (power a) U
  let jointPower = power (Joint c choice)
  check "joint power queries also require an individual component" (Left (NonAtomicQuery jointPower))
    (query delegated jointPower)
  let exact = fixture [norm 1 Always (privilege (Joint a b)), norm 2 Always (immunity choice),
                       norm 3 Always (power a), norm 4 Always (power b)] []
  checkStatus "joint privilege remains exact" exact (privilege (Joint b a)) T
  checkStatus "joint privilege does not imply its member" exact (privilege a) U
  checkStatus "elective immunity remains exact" exact (immunity choice) T
  check "exact privileges and immunities remain whole in the snapshot"
    (Right (Map.fromList [(privilege (Joint a b), T), (immunity choice, T), (power a, T), (power b, T)]))
    (queryAll exact)
  let dualJoint = duty (Negate (Elective (Negate a) (Negate b)))
      normalized = fixture [norm 1 Always dualJoint] []
  check "De Morgan and double negation normalize before splitting"
    (Right (Map.fromList [(duty a, T), (duty b, T)])) (queryAll normalized)
  check "a query cannot hide a joint behind negation" (Left (NonAtomicQuery dualJoint))
    (query normalized dualJoint)

  let release = Rule 1 (RequireAction weather) (Act notice)
      consequent = norm 2 (And (RequireAction notice) (Not (RequireAction b))) (duty a)
      useRelation = norm 3 (Or (RequireRelation (duty a)) Never) (power b)
      snapshotValue occurred = fixture [release, consequent, useRelation] [(weather, occurred), (b, False)]
  checkStatus "emission and relation prerequisites are evaluated in order" (snapshotValue True) (power b) T
  checkStatus "an untriggered producer leaves its action false" (snapshotValue False) (power b) N
  check "emitted deeds affect the legal snapshot through their dependent relations"
    (Right (Map.fromList [(duty a, T), (power b, T)]))
    (queryAll (snapshotValue True))
  let foreignNotice = Atom "issue" superior superior
      modular = context
        [ Jurisdiction forum 10 (Set.singleton (norm 1 (RequireAction foreignNotice) (duty a)))
        , Jurisdiction superior 20 Set.empty
        ] [(foreignNotice, True)]
  checkStatus "a registered foreign institutional observation is accepted" modular (duty a) T
  let secondProducer = Rule 4 Always (Act notice)
      multiple = fixture [release, secondProducer, consequent] [(weather, False), (b, False)]
  checkStatus "one triggered producer suffices for a shared deed" multiple (duty a) T
  let named = duty (Joint a b)
      jointPrerequisite = fixture [norm 1 Always named, norm 2 (RequireRelation named) (power c)] []
  check "joint prerequisites work internally and the snapshot lists only the defined components"
    (Right (Map.fromList [(duty a, T), (duty b, T), (power c, T)])) (queryAll jointPrerequisite)
  let snapshot = fixture
        [ norm 1 Always named
        , norm 2 Never (power (Joint b c))
        , norm 3 Always (privilege (Negate b))
        ] []
  check "snapshot yields each smallest defined relation with T, D or N"
    (Right (Map.fromList [(duty a, T), (duty b, D), (power b, N), (power c, N), (privilege (Negate b), T)]))
    (queryAll snapshot)
  check "an empty snapshot has no defined relations" (Right Map.empty) (queryAll (fixture [] []))

actorTests :: IO ()
actorTests = do
  check "Anyone matches a person" True (matchesAgent anyone "FedEx")
  check "Anyone matches a jurisdiction" True (matchesAgent anyone forum)
  check "Anyone excludes nature" False (matchesAgent anyone world)
  check "named actors require exact equality" False (matchesAgent "Alice" "Bob")
  check "the wildcard applies only to the pattern" False (matchesAgent "FedEx" anyone)
  check "World still matches itself" True (matchesAgent world world)
  let deliveryBy actor = Atom "deliver parcel" actor world
      threshold = norm 1 (RequireAction (deliveryBy anyone)) (duty a)
      observedDelivery actor = fixture [threshold] [(deliveryBy actor, True)]
  checkStatus "a concrete observation satisfies an Anyone condition" (observedDelivery "FedEx") (duty a) T
  checkStatus "nature cannot trigger an Anyone condition" (observedDelivery world) (duty a) N
  checkStatus "a false observation does not satisfy an Anyone condition"
    (fixture [threshold] [(deliveryBy "FedEx", False)]) (duty a) N
  let named = norm 1 (RequireAction (deliveryBy "Alice")) (duty a)
  checkStatus "Bob's deed does not activate a rule requiring Alice's deed"
    (fixture [named] [(deliveryBy "Alice", False), (deliveryBy "Bob", True)]) (duty a) N
  check "an Anyone condition still needs a feed for the named deed and grounding"
    (Left (MissingObservations [deliveryBy anyone]))
    (validate (fixture [threshold] [(Atom "deliver parcel" "Alice" forum, True)]))
  let institutional = norm 1 (RequireAction (Atom "notify" anyone forum)) (duty a)
      generated = fixture [institutional, Rule 2 Always (Act notice)] []
  checkStatus "an emitted action satisfies an Anyone condition" generated (duty a) T
  let selfReferential = Rule 1 (RequireAction (Atom "notify" anyone forum)) (Act notice)
  check "wildcard action dependencies participate in cycle checks"
    (Left (CyclicDependencies [(forum, 1)])) (validate (fixture [selfReferential] []))
  let hypothetical = Atom "notify" anyone forum
  check "an Act rule needs a concrete actor"
    (Left (UnauthorizedInstitutionalAction (forum, 1) hypothetical))
    (validate (fixture [Rule 1 Always (Act hypothetical)] []))
  check "a wildcard observation cannot be inserted"
    (Left (NonConcreteObservation hypothetical)) (observe hypothetical True (fixture [] []))
  check "building the observation map directly cannot bypass validation"
    (Left (NonConcreteObservation hypothetical)) (queryAll (fixture [] [(hypothetical, False)]))
  check "World is a valid actor for a factual observation"
    (Right (fixture [] [(weather, True)])) (observe weather True (fixture [] []))

  let wheatDelivery actor = Atom "deliver_wheat" actor world
      delegatedDuty = JuralRelation Duty (wheatDelivery anyone) "Alice" "Buyer" forum
      agreement = [norm 1 Always delegatedDuty, norm 2 (RequireAction (action delegatedDuty)) (power c)]
      delegateDelivered = fixture agreement [(wheatDelivery "FedEx", True)]
      worldDelivered = fixture agreement [(wheatDelivery world, True)]
  checkStatus "a relation can conclude a duty over delegable conduct"
    (fixture [norm 1 Always delegatedDuty] []) delegatedDuty T
  checkStatus "an observed third-party delivery triggers the performance condition"
    delegateDelivered (power c) T
  checkStatus "an act of nature does not trigger the performance condition"
    worldDelivered (power c) N
  checkStatus "performance does not transfer the duty to the performer"
    delegateDelivered (delegatedDuty { holder = "FedEx" }) U
  checkStatus "a general delivery duty does not require one named performer"
    delegateDelivered (delegatedDuty { action = wheatDelivery "FedEx" }) U
  let unidentifiedDuty = delegatedDuty { holder = anyone }
  check "the duty holder must identify a party"
    (Left (NonConcreteRelationParty unidentifiedDuty))
    (validate (fixture [norm 1 Always unidentifiedDuty] []))
  check "an ad hoc relation query also needs identified parties"
    (Left (NonConcreteRelationParty unidentifiedDuty)) (query delegateDelivered unidentifiedDuty)

defeatTests :: IO ()
defeatTests = do
  let absence = Negate (Joint a b)
      exclusion = norm 15 Always (privilege absence)
      separated = fixture [norm 10 Always (duty a), exclusion, norm 20 Always (duty b)] []
  checkStatus "effective joint exclusion defeats the weakest component" separated (duty a) D
  checkStatus "stronger companion stays vested" separated (duty b) T
  checkStatus "exact exclusion does not assert a component privilege" separated (privilege (Negate a)) U

  let tied = fixture [norm 10 Always (duty (Joint a b)), exclusion] []
      independent = fixture [norm 10 Always (duty (Joint a b)), exclusion, norm 5 Always (duty a)] []
      canonicalExclusion = privilege (Elective (Negate a) (Negate b))
  check "same-rule components fall together"
    (Right (Map.fromList [(duty a, D), (duty b, D), (canonicalExclusion, T)])) (queryAll tied)
  checkStatus "independent support survives defeat of the joint rule" independent (duty a) T
  checkStatus "the other component stays defeated" independent (duty b) D

  let superiorJoint = fixture [exclusion, norm 20 Always (duty (Joint a b))] []
  checkStatus "higher support for all components defeats the exclusion" superiorJoint (privilege absence) D
  let negativeDuty = norm 15 Always (duty absence)
      dualBundle = fixture [norm 9 Always (duty a), negativeDuty, norm 8 Always (duty b)] []
  checkStatus "affirmative duty over the dual defeats the weakest component" dualBundle (duty b) D
  checkStatus "stronger component survives the dual duty" dualBundle (duty a) T

  let dormantPartner = fixture [norm 10 Always (duty a), exclusion, norm 20 Never (duty b)] []
  checkStatus "dormant companion cannot defeat a component" dormantPartner (duty a) T
  check "N dominates D when aggregating a joint prerequisite" N (andTDNU D N)
  let dutyRevives = fixture
        [ norm 10 Always (duty a)
        , norm 20 Always (duty (Negate a))
        , norm 30 Always (privilege a)
        ] []
  checkStatus "a defeated exception cannot preempt a lower rule" dutyRevives (duty a) T
  checkStatus "triggered but defeated is distinct from dormant" dutyRevives (duty (Negate a)) D
  let opposition = fixture [norm 1 Always (power a), norm 2 Always (immunity a)] []
  checkStatus "immunity reverses the parties of the opposed power" opposition (power a) D
  let collectiveImmunity = fixture [norm 1 Always (power a), norm 2 Always (immunity (Joint a b)),
                                    norm 3 Always (power b)] []
  checkStatus "joint immunity defeats a weaker power through its stronger companion" collectiveImmunity (power a) D
  checkStatus "joint immunity stays exact" collectiveImmunity (immunity a) U

  let interForum = context
        [ Jurisdiction forum 10 (Set.singleton (norm 999 Always (duty a)))
        , Jurisdiction superior 20 (Set.singleton (norm 0 Always (privilege (Negate a))))
        ] []
  checkStatus "lex superior takes precedence over local rule priority" interForum (duty a) D

validationTests :: IO ()
validationTests = do
  let unknown = Atom "unknown" "person" "unknown"
      owner = (forum, 1)
      scopeError = Left (UnknownJurisdiction "unknown")
  check "unknown action grounding in a relation conclusion" scopeError
    (validate (fixture [norm 1 Always (duty unknown)] []))
  check "unknown jurisdiction in an observation" scopeError (validate (fixture [] [(unknown, True)]))
  check "unknown jurisdiction in a query" scopeError (query (fixture [] []) (duty unknown))
  check "every missing atom in the condition is reported, even in inactive branches"
    (Left (MissingObservations [a, b]))
    (validate (fixture [norm 1 (Or Always (RequireAction (Joint b a))) (duty c)] []))
  check "opposition alone does not define the exact prerequisite"
    (Left (RequiringUndefinedRelation (forum, 2) (duty a)))
    (validate (fixture [norm 1 Always (privilege (Negate a)),
                        norm 2 (RequireRelation (duty a)) (duty b)] []))
  check "a joint prerequisite needs a candidate for each component"
    (Left (RequiringUndefinedRelation (forum, 2) (duty (Joint a b))))
    (validate (fixture [norm 1 Always (duty a), norm 2 (RequireRelation (duty (Joint a b))) (duty c)] []))
  check "a different party does not define the prerequisite"
    (Left (RequiringUndefinedRelation (forum, 2) (duty a)))
    (validate (fixture [norm 1 Always ((duty a) { holder = "somebody else" }),
                        norm 2 (RequireRelation (duty a)) (duty b)] []))
  check "compound observation" (Left (NonAtomicObservation (Negate a)))
    (validate (fixture [] [(Negate a, True)]))
  check "contention is invalid even with a dormant producer" (Left (ContentiousObservation owner notice))
    (validate (fixture [Rule 1 Never (Act notice)] [(notice, False)]))
  check "duplicate source priority" (Left (DuplicateJurisdictionPriority 10))
    (validate (context [Jurisdiction forum 10 Set.empty, Jurisdiction superior 10 Set.empty] []))
  check "duplicate rule priority" (Left (DuplicateRulePriority forum 1))
    (validate (fixture [norm 1 Always (duty a), norm 1 Always (duty b)] []))
  let cycleRules =
        [ Rule 1 (RequireRelation (duty a)) (Act notice)
        , norm 2 (RequireAction notice) (duty a)
        , norm 3 (RequireRelation (duty a)) (power b)
        ]
  check "mixed cycle reports actual cycle members only"
    (Left (CyclicDependencies [(forum, 1), (forum, 2)])) (validate (fixture cycleRules []))
  let preemptionCycle = fixture [norm 1 Always (duty a), norm 2 (RequireRelation (duty a)) (duty (Negate a))] []
  check "defeat edges participate in cycle validation"
    (Left (CyclicDependencies [(forum, 1), (forum, 2)])) (validate preemptionCycle)
  let selfConflict = duty (Joint (Joint a b) (Elective (Negate a) (Negate b)))
  check "one rule cannot impose a duty and its compound dual" (Left (InconsistentDuties owner))
    (validate (fixture [norm 1 Never selfConflict] []))
  let compoundDeed = Joint notice (Atom "file" forum forum)
  check "Act accepts literal atoms only" (Left (NonAtomicInstitutionalAction owner compoundDeed))
    (validate (fixture [Rule 1 Always (Act compoundDeed)] []))
  check "an institutional rule cannot impersonate World" (Left (UnauthorizedInstitutionalAction owner weather))
    (validate (fixture [Rule 1 Always (Act weather)] []))
  check "an institutional rule cannot emit a physical event" (Left (UnauthorizedInstitutionalAction owner a))
    (validate (fixture [Rule 1 Always (Act a)] []))
  let above deed = context [Jurisdiction forum 10 (Set.singleton (Rule 1 Always (Act deed))),
                            Jurisdiction superior 20 Set.empty] []
      higherActor = Atom "order" superior forum
      higherGround = Atom "order" forum superior
  check "a source cannot command a superior actor" (Left (UnauthorizedInstitutionalAction owner higherActor))
    (validate (above higherActor))
  check "a source cannot alter a superior jurisdiction" (Left (UnauthorizedInstitutionalAction owner higherGround))
    (validate (above higherGround))
  let lower = context [Jurisdiction forum 10 (Set.singleton (norm 1 (RequireAction notice) (duty a))),
                        Jurisdiction superior 20 (Set.singleton (Rule 1 Always (Act notice)))] []
  checkStatus "an act can be grounded in a subordinate jurisdiction" lower (duty a) T
  let invalid = fixture [norm 1 (RequireAction a) (duty b)] [(Joint a b, True)]
  check "category A diagnostics precede category B diagnostics"
    (Left (MissingObservations [a])) (validate invalid)
