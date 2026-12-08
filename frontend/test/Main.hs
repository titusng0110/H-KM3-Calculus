module Main (main) where

import HKM3
import Control.Exception (evaluate)
import Control.Monad (forM_, unless)
import Data.List (permutations)
import qualified Data.Set as Set
import System.Exit (exitFailure)
import System.Timeout (timeout)

assert :: String -> Bool -> IO ()
assert name ok = unless ok $ putStrLn ("FAIL: " ++ name) >> exitFailure

a, b, c :: Action
a = Atom "a" Nothing
b = Atom "b" Nothing
c = Atom "c" Nothing

q :: HohfeldianType -> Action -> JuralRelation
q t x = JuralRelation t x "alice" "bob" "j"

snapshot :: [Rule] -> Context
snapshot rs = addJurisdiction (Jurisdiction "j" 1 (Set.fromList rs)) observedAtoms

observedAtoms :: Context
observedAtoms = foldr (\atomic context -> setObservation atomic False context) emptyContext [a, b, c]

setObservation :: Action -> Bool -> Context -> Context
setObservation observedAction occurred context =
  either (error . show) id (observe observedAction occurred context)

expect :: String -> Context -> JuralRelation -> Bool -> IO ()
expect name ctx rel answer = assert name (query ctx rel == Right answer)

main :: IO ()
main = do
  let vals = [T,F,U]
  mapM_ (\x -> do
    assert "involution" (notM3 (notM3 x) == x)
    mapM_ (\y -> assert "De Morgan" (notM3 (andK x y) == orK (notM3 x) (notM3 y))) vals) vals
  assert "conditional abstains" (condM3 U T T == U)
  assert "Kleene truth tables"
    (map (uncurry andK) [(x,y) | x <- vals, y <- vals] == [T,F,U,F,F,F,U,F,U]
      && map (uncurry orK) [(x,y) | x <- vals, y <- vals] == [T,T,T,T,F,U,T,U,U])
  assert "action ACI" (equivalentAction (Joint a (Joint b a)) (Joint b a))
  assert "action De Morgan" (equivalentAction (Negate (Joint a b)) (Elective (Negate a) (Negate b)))
  assert "action double negation" (equivalentAction (Negate (Negate a)) a)
  assert "an action differs from its negation" (not (equivalentAction a (Negate a)))
  let unobserved = addJurisdiction (Jurisdiction "j" 1 (Set.singleton (Rule 1 Always (q Duty a)))) emptyContext
  assert "conclusion does not need an observation" (validate unobserved == Right ())
  assert "unobserved conclusion can be established" (query unobserved (q Duty a) == Right True)
  let duplicateEmptyJurisdictions = addJurisdiction (Jurisdiction "first" 9 Set.empty)
        (addJurisdiction (Jurisdiction "second" 9 Set.empty) emptyContext)
  assert "duplicate jurisdiction priority is rejected even with no rules"
    (validate duplicateEmptyJurisdictions == Left (DuplicateJurisdictionPriority 9))
  let replacedJurisdiction = addJurisdiction (Jurisdiction "same" 9 Set.empty)
        (addJurisdiction (Jurisdiction "same" 9 Set.empty) emptyContext)
  assert "replacing the same jurisdiction does not create a duplicate"
    (validate replacedJurisdiction == Right ())
  let nestedAtoms = addJurisdiction (Jurisdiction "j" 1
        (Set.singleton (Rule 1 (RequireAction (Negate (Joint a b))) (q Duty c)))) emptyContext
  assert "all atoms in RequireAction need observations" (validate nestedAtoms == Left (MissingObservations [a,b]))
  let unusedAtom = Atom "unregistered" Nothing
  assert "query atom need not be observed" (query (snapshot []) (q Duty unusedAtom) == Right False)
  assert "relation prerequisite atom need not be observed"
    (evalElement (snapshot []) (RequireRelation (q Duty unusedAtom)) == Right F)
  assert "standalone condition atom must be observed"
    (evalElement (snapshot []) (RequireAction unusedAtom) == Left (MissingObservations [unusedAtom]))
  let referencedRule = Jurisdiction "j" 1 (Set.fromList
        [Rule 1 (RequireAction b) (q Duty a), Rule 2 (RequireRelation (q Duty a)) (q Duty c)])
      referencedContext = addJurisdiction referencedRule emptyContext
  assert "relation dependencies retain required action observations"
    (validate referencedContext == Left (MissingObservations [b]))
  expect "only indirectly observed action is needed"
    (setObservation b True referencedContext) (q Duty c) True
  let absent = snapshot []
  expect "absent duty" absent (q Duty a) False
  expect "absent privilege" absent (q Privilege a) False
  expect "absent power" absent (q Power a) False
  expect "absent immunity" absent (q Immunity a) False
  let privilege = snapshot [Rule 1 Always (q Privilege a)]
  expect "explicit privilege" privilege (q Privilege a) True
  expect "privilege denies duty to refrain" privilege (q Duty (Negate a)) False
  let immunity = q Immunity a
      reversePower = JuralRelation Power a "bob" "alice" "j"
      immune = snapshot [Rule 1 Always immunity]
  expect "explicit immunity" immune immunity True
  expect "immunity denies counterparty power" immune reversePower False
  let revived = snapshot [Rule 1 Always (q Duty a), Rule 2 Always (q Duty (Negate a)),
                          Rule 3 Always (q Privilege a)]
  expect "defeated defeater revives original duty" revived (q Duty a) True
  expect "defeated contrary duty" revived (q Duty (Negate a)) False
  let trigger = snapshot [Rule 1 (RequireAction a) (q Duty b)]
  expect "explicit false observation leaves rule dormant" trigger (q Duty b) False
  expect "observation enables rule" (setObservation a True trigger) (q Duty b) True
  expect "observation can be replaced" (setObservation a False (setObservation a True trigger)) (q Duty b) False
  let compoundObservation = snapshot [Rule 1 (RequireAction (Joint a b)) (q Duty c)]
  assert "compound action cannot be observed"
    (observe (Joint a b) True compoundObservation == Left (NonAtomicObservation (Joint a b)))
  assert "elective action cannot be observed"
    (observe (Elective a b) True compoundObservation == Left (NonAtomicObservation (Elective a b)))
  assert "negated atom cannot be observed"
    (observe (Negate a) True compoundObservation == Left (NonAtomicObservation (Negate a)))
  expect "joint condition derives from atoms" (setObservation b True (setObservation a True compoundObservation)) (q Duty c) True
  expect "joint condition requires both atoms" (setObservation a True compoundObservation) (q Duty c) False
  let dualObservation = snapshot [Rule 1 (RequireAction (Negate (Joint a b))) (q Duty c)]
  expect "negation and elective derive from atoms" dualObservation (q Duty c) True
  expect "negated joint is false when both occur"
    (setObservation b True (setObservation a True dualObservation)) (q Duty c) False
  let electiveObservation = snapshot [Rule 1 (RequireAction (Elective a b)) (q Duty c)]
  expect "elective is false when neither atom occurs" electiveObservation (q Duty c) False
  expect "elective follows either atomic observation" (setObservation b True electiveObservation) (q Duty c) True
  let negTrigger = snapshot [Rule 1 (NotM3 (RequireAction a)) (q Duty b)]
  expect "negative observation" negTrigger (q Duty b) True
  let relTrigger = snapshot [Rule 1 Always (q Duty a), Rule 2 (RequireRelation (q Duty a)) (q Power b)]
  expect "relation prerequisite" relTrigger (q Power b) True
  let silent = snapshot [Rule 1 (NotM3 (RequireRelation (q Duty a))) (q Power b)]
  expect "negated Boolean relation prerequisite" silent (q Power b) True
  let products = snapshot [Rule 1 Always (q Duty a), Rule 2 Always (q Duty b)]
  expect "joint product" products (q Duty (Joint a b)) True
  expect "Ross shield" products (q Duty (Elective a b)) False
  let jointRule = snapshot [Rule 1 Always (q Duty (Joint a b))]
  expect "joint rule covers first leaf" jointRule (q Duty a) True
  expect "joint rule covers second leaf" jointRule (q Duty b) True
  expect "joint rule establishes the joint query" jointRule (q Duty (Joint a b)) True
  let nestedJoint = snapshot [Rule 1 Always (q Duty (Joint (Elective a b) c))]
  expect "joint desugaring retains elective component" nestedJoint (q Duty (Elective a b)) True
  expect "joint desugaring retains separate component" nestedJoint (q Duty c) True
  expect "joint desugaring does not split alternatives" nestedJoint (q Duty a) False
  let waived = snapshot [Rule 1 Always (q Duty (Joint a b)),
                          Rule 2 Always (q Privilege (Negate b))]
  expect "waiver keeps other bundled duty" waived (q Duty a) True
  expect "waiver defeats only its bundled duty" waived (q Duty b) False
  expect "waiver affects joint query" waived (q Duty (Joint a b)) False
  expect "waiver is established" waived (q Privilege (Negate b)) True
  let revivedBundle = snapshot [Rule 1 Always (q Duty (Joint a b)),
         Rule 2 Always (q Duty (Negate b)), Rule 3 Always (q Privilege b)]
  expect "opposite duty leaves unrelated bundled duty intact" revivedBundle (q Duty a) True
  expect "defeated opposite duty revives bundled duty" revivedBundle (q Duty b) True
  expect "opposite duty is defeated" revivedBundle (q Duty (Negate b)) False
  let oppositeBundle = snapshot [Rule 1 Always (q Duty (Joint a b)),
                                 Rule 2 Always (q Duty (Negate b))]
  expect "opposite duty defeats only opposing leaf" oppositeBundle (q Duty b) False
  expect "opposite duty does not defeat other leaf" oppositeBundle (q Duty a) True
  let fullOpposition = snapshot [Rule 10 Always (q Duty (Joint a b)),
                                 Rule 20 Always (q Duty (Negate (Joint a b)))]
  assert "joint bundle and its opposite are inconsistent" (case validate fullOpposition of
    Left (InconsistentDuties _ _) -> True; _ -> False)
  let reversedOpposition = snapshot [Rule 10 Always (q Duty (Negate (Joint a b))),
                                     Rule 20 Always (q Duty (Joint a b))]
  expect "higher joint duty defeats lower exclusion" reversedOpposition (q Duty (Joint a b)) True
  expect "lower exclusion is defeated" reversedOpposition (q Duty (Negate (Joint a b))) False
  let inactiveOpposition = snapshot [Rule 10 Always (q Duty (Joint a b)),
                                     Rule 20 Never (q Duty (Negate (Joint a b)))]
  expect "inactive opposite duty cannot defeat" inactiveOpposition (q Duty (Joint a b)) True
  let revivedOpposition = snapshot [Rule 10 Always (q Duty (Joint a b)),
        Rule 20 Always (q Duty (Negate (Joint a b))), Rule 30 Always (q Privilege (Joint a b))]
  expect "defeated opposite duty revives joint duty" revivedOpposition (q Duty (Joint a b)) True
  expect "defeated whole-action opponent stays defeated" revivedOpposition (q Duty (Negate (Joint a b))) False
  let combinedConflict = snapshot [Rule 10 Always (q Duty a), Rule 11 Always (q Duty b),
                                   Rule 20 Always (q Duty (Negate (Joint a b)))]
  expect "higher exclusion defeats the lower component" combinedConflict (q Duty a) False
  expect "higher exclusion preserves the higher component" combinedConflict (q Duty b) True
  expect "higher exclusion remains established" combinedConflict (q Duty (Negate (Joint a b))) True
  let zombieDuty = snapshot [Rule 10 Always (q Duty a), Rule 15 Always (q Privilege (Negate (Joint a b))),
                             Rule 20 Always (q Duty b)]
  expect "joint privilege and higher B defeat lower A" zombieDuty (q Duty a) False
  expect "joint privilege does not defeat higher B" zombieDuty (q Duty b) True
  expect "joint privilege excludes the joint duty" zombieDuty (q Duty (Joint a b)) False
  let lowerExclusion = snapshot [Rule 5 Always (q Duty (Elective (Negate a) (Negate b))),
                                 Rule 10 Always (q Duty a), Rule 20 Always (q Duty b)]
  expect "higher components defeat lower exclusion" lowerExclusion (q Duty (Joint a b)) True
  expect "defeated exclusion is absent" lowerExclusion (q Duty (Negate (Joint a b))) False
  let higherExclusion = snapshot [Rule 10 Always (q Duty a), Rule 12 Always (q Duty b),
                                  Rule 20 Always (q Duty (Elective (Negate a) (Negate b)))]
  expect "higher exclusion and B defeat A" higherExclusion (q Duty a) False
  expect "higher exclusion preserves B" higherExclusion (q Duty b) True
  expect "higher exclusion excludes joint" higherExclusion (q Duty (Joint a b)) False
  expect "higher exclusion is established" higherExclusion (q Duty (Negate (Joint a b))) True
  let inactiveExclusion = snapshot [Rule 10 Always (q Duty a),
        Rule 15 Never (q Privilege (Negate (Joint a b))), Rule 20 Always (q Duty b)]
  expect "inactive exclusion does not defeat a component" inactiveExclusion (q Duty a) True
  expect "inactive exclusion leaves the joint established" inactiveExclusion (q Duty (Joint a b)) True
  let inactiveSupport = snapshot [Rule 10 Always (q Duty a),
        Rule 15 Always (q Privilege (Negate (Joint a b))), Rule 20 Never (q Duty b)]
  expect "inactive support cannot defeat another component" inactiveSupport (q Duty a) True
  let conditionalExclusion = snapshot [Rule 10 Always (q Duty a),
        Rule 15 (RequireAction c) (q Privilege (Negate (Joint a b))), Rule 20 Always (q Duty b)]
  expect "false exclusion trigger remains inactive" conditionalExclusion (q Duty a) True
  expect "observed exclusion trigger defeats lower component"
    (setObservation c True conditionalExclusion) (q Duty a) False
  let conditionalSupport = snapshot [Rule 10 Always (q Duty a),
        Rule 15 Always (q Privilege (Negate (Joint a b))), Rule 20 (RequireAction c) (q Duty b)]
  expect "inactive conditional support does not defeat component" conditionalSupport (q Duty a) True
  expect "active conditional support defeats component" (setObservation c True conditionalSupport) (q Duty a) False
  let revivedLowerComponent = snapshot [Rule 10 Always (q Duty a),
        Rule 15 Always (q Privilege (Negate (Joint a b))), Rule 20 Always (q Duty b),
        Rule 30 Always (q Duty a)]
  expect "higher support defeats exclusion and revives the joint" revivedLowerComponent (q Duty (Joint a b)) True
  expect "defeated exclusion no longer establishes privilege" revivedLowerComponent
    (q Privilege (Negate (Joint a b))) False
  let threeComponentExclusion = snapshot [Rule 10 Always (q Duty a), Rule 12 Always (q Duty b),
        Rule 14 Always (q Duty c), Rule 20 Always (q Duty (Negate (Joint a (Joint b c))))]
  expect "three-way exclusion defeats lowest supported component" threeComponentExclusion (q Duty a) False
  expect "three-way exclusion preserves middle component" threeComponentExclusion (q Duty b) True
  expect "three-way exclusion preserves highest component" threeComponentExclusion (q Duty c) True
  let bundledExclusionAction = Joint (Negate (Joint a b)) c
      higherBundledExclusion = snapshot [Rule 10 Always (q Duty a), Rule 12 Always (q Duty b),
                                         Rule 20 Always (q Duty bundledExclusionAction)]
  expect "nested exclusion defeats lower component" higherBundledExclusion (q Duty a) False
  expect "nested exclusion preserves higher component" higherBundledExclusion (q Duty b) True
  expect "unrelated part of bundled exclusion remains established" higherBundledExclusion (q Duty c) True
  let lowerBundledExclusion = snapshot [Rule 5 Always (q Duty bundledExclusionAction),
                                       Rule 10 Always (q Duty a), Rule 12 Always (q Duty b)]
  expect "higher components defeat nested exclusion" lowerBundledExclusion (q Duty (Negate (Joint a b))) False
  expect "defeat of nested exclusion leaves unrelated bundled component" lowerBundledExclusion (q Duty c) True
  let multipleExclusions = snapshot [Rule 10 Always (q Duty a), Rule 12 Always (q Duty b),
        Rule 14 Always (q Duty c), Rule 20 Always
          (q Duty (Joint (Negate (Joint a b)) (Negate (Joint b c))))]
  expect "later defeated support allows first component to revive" multipleExclusions (q Duty a) True
  expect "second exclusion defeats its lower component" multipleExclusions (q Duty b) False
  expect "highest component of multiple exclusions remains" multipleExclusions (q Duty c) True
  let bundledHigherSupport = snapshot [Rule 10 Always (q Duty c),
        Rule 12 Always (q Duty (Joint a b)), Rule 20 Always (q Duty (Negate (Joint a (Joint b c))))]
  expect "one higher joint rule can support the other exclusion components" bundledHigherSupport (q Duty c) False
  expect "higher joint support remains established" bundledHigherSupport (q Duty (Joint a b)) True
  let otherPartyExclusion = JuralRelation Duty (Negate (Joint a b)) "charlie" "dana" "j"
      scopedExclusion = snapshot [Rule 10 Always (q Duty a), Rule 12 Always (q Duty b),
                                  Rule 20 Always otherPartyExclusion]
  expect "exclusion does not defeat a different party's duty" scopedExclusion (q Duty a) True
  let exclusionDependsOnComponent = snapshot [Rule 10 Always (q Duty a), Rule 15
        (RequireRelation (q Duty a)) (q Privilege (Negate (Joint a b))), Rule 20 Always (q Duty b)]
  assert "component-to-exclusion dependency cycle is rejected"
    (case validate exclusionDependsOnComponent of Left (CyclicDependencies _) -> True; _ -> False)
  let supportingRuleDependsOnComponent = snapshot [Rule 10 Always (q Duty a),
        Rule 15 Always (q Privilege (Negate (Joint a b))),
        Rule 20 (RequireRelation (q Duty a)) (q Duty b)]
  assert "component-to-support dependency cycle is rejected"
    (case validate supportingRuleDependsOnComponent of Left (CyclicDependencies _) -> True; _ -> False)
  let incompleteSupport = snapshot [Rule 5 Always (q Duty (Negate (Joint a b))),
        Rule 10 (RequireRelation (q Duty (Negate (Joint a b)))) (q Duty a)]
  incompleteResult <- timeout 5000000 (evaluate (query incompleteSupport (q Duty (Negate (Joint a b))) == Right True))
  assert "incomplete support does not recurse into an unnecessary dependency" (incompleteResult == Just True)
  let inactiveBundle = snapshot [Rule 10 Never (q Duty (Joint a b)),
                                 Rule 20 Always (q Duty (Negate (Joint a b)))]
      inactiveSeparate = snapshot [Rule 10 Never (q Duty a), Rule 11 Never (q Duty b),
                                   Rule 20 Always (q Duty (Negate (Joint a b)))]
  assert "inactive bundled and separate duties validate equally"
    (validate inactiveBundle == validate inactiveSeparate)
  assert "inactive bundled and separate duties evaluate equally"
    (all (\relation -> query inactiveBundle relation == query inactiveSeparate relation)
      [q Duty a, q Duty b, q Duty (Joint a b), q Duty (Negate (Joint a b))])
  let jointPower = snapshot [Rule 1 Always (q Power (Joint a b))]
  expect "joint power covers leaves" jointPower (q Power a) True
  expect "joint power covers joint query" jointPower (q Power (Joint a b)) True
  let jointImmunity = JuralRelation Immunity (Joint a b) "bob" "alice" "j"
      immunityA = JuralRelation Immunity a "bob" "alice" "j"
      powerOverridesImmunity = snapshot [Rule 10 Always jointImmunity,
                                        Rule 20 Always (q Power (Joint a b))]
  let powerZombie = snapshot [Rule 10 Always (q Power a), Rule 15 Always jointImmunity,
                              Rule 20 Always (q Power b)]
  expect "joint immunity and higher B defeat lower power A" powerZombie (q Power a) False
  expect "joint immunity preserves higher power B" powerZombie (q Power b) True
  expect "joint immunity remains established" powerZombie jointImmunity True
  expect "higher joint power is established" powerOverridesImmunity (q Power (Joint a b)) True
  expect "higher joint power defeats exact immunity" powerOverridesImmunity jointImmunity False
  let separatePowers = snapshot [Rule 10 Always jointImmunity,
        Rule 20 Always (q Power a), Rule 21 Always (q Power b)]
  expect "separate higher powers establish joint power" separatePowers (q Power (Joint a b)) True
  expect "separate higher powers defeat joint immunity" separatePowers jointImmunity False
  assert "bundled and separate higher powers agree"
    (all (\relation -> query powerOverridesImmunity relation == query separatePowers relation)
      [jointImmunity, q Power (Joint a b), q Power a, q Power b])
  let onePower = snapshot [Rule 10 Always jointImmunity, Rule 20 Always (q Power a)]
  expect "one higher power does not defeat joint immunity" onePower jointImmunity True
  expect "one higher power remains established" onePower (q Power a) True
  expect "joint immunity does not grant component immunity" onePower immunityA False
  let otherPartyPowerB = JuralRelation Power b "charlie" "alice" "j"
      differentParties = snapshot [Rule 10 Always jointImmunity, Rule 20 Always (q Power a),
                                   Rule 21 Always otherPartyPowerB]
  expect "a different party cannot complete the joint power" differentParties jointImmunity True
  let inactiveSeparatePower = snapshot [Rule 10 Always jointImmunity,
        Rule 20 Always (q Power a), Rule 21 Never (q Power b)]
  expect "inactive component cannot defeat joint immunity" inactiveSeparatePower jointImmunity True
  let conditionalSeparatePower = snapshot [Rule 10 Always jointImmunity,
        Rule 20 (RequireAction c) (q Power a), Rule 21 Always (q Power b)]
  expect "dormant observed trigger leaves joint immunity" conditionalSeparatePower jointImmunity True
  expect "observed trigger enables separately supported defeat"
    (setObservation c True conditionalSeparatePower) jointImmunity False
  let separatelyDefeatedPower = snapshot [Rule 10 Always jointImmunity,
        Rule 20 Always (q Power a), Rule 21 Always (q Power b), Rule 30 Always immunityA]
  expect "defeated separate component leaves joint immunity" separatelyDefeatedPower jointImmunity True
  let separatelyRevivedPower = snapshot [Rule 10 Always jointImmunity,
        Rule 20 Always (q Power a), Rule 21 Always (q Power b), Rule 30 Always immunityA,
        Rule 40 Always (q Power a)]
  expect "revived separate component defeats joint immunity" separatelyRevivedPower jointImmunity False
  let threeWayImmunity = JuralRelation Immunity (Joint a (Joint b c)) "bob" "alice" "j"
      threeWayPowers = snapshot [Rule 10 Always threeWayImmunity, Rule 20 Always (q Power a),
                                  Rule 21 Always (q Power b), Rule 22 Always (q Power c)]
      incompleteThreeWay = snapshot [Rule 10 Always threeWayImmunity,
                                      Rule 20 Always (q Power a), Rule 21 Always (q Power b)]
  expect "all three separate components defeat nested joint immunity" threeWayPowers threeWayImmunity False
  expect "two of three components do not defeat nested joint immunity" incompleteThreeWay threeWayImmunity True
  let mixedPriorityPower = snapshot [Rule 5 Always (q Power a), Rule 10 Always jointImmunity,
                                    Rule 20 Always (q Power b)]
  expect "every defeating component must have higher priority" mixedPriorityPower jointImmunity True
  let immunityOverridesPower = snapshot [Rule 10 Always (q Power (Joint a b)),
                                        Rule 20 Always jointImmunity]
  expect "higher exact immunity is established" immunityOverridesPower jointImmunity True
  expect "higher exact immunity denies joint power" immunityOverridesPower (q Power (Joint a b)) False
  expect "exact immunity leaves component power intact" immunityOverridesPower (q Power a) True
  let partlyDefeatedPower = snapshot [Rule 10 Always jointImmunity,
        Rule 20 Always (q Power (Joint a b)), Rule 30 Always immunityA]
  assert "bundled and separate partially defeated powers agree"
    (all (\relation -> query partlyDefeatedPower relation == query separatelyDefeatedPower relation)
      [jointImmunity, q Power (Joint a b), q Power a, q Power b])
  expect "partly defeated power cannot defeat joint immunity" partlyDefeatedPower jointImmunity True
  expect "partly defeated power does not establish joint power" partlyDefeatedPower (q Power (Joint a b)) False
  expect "unaffected component power stays established" partlyDefeatedPower (q Power b) True
  let revivedPower = snapshot [Rule 10 Always jointImmunity,
        Rule 20 Always (q Power (Joint a b)), Rule 30 Always immunityA, Rule 40 Always (q Power a)]
  expect "revived component restores whole joint power" revivedPower (q Power (Joint a b)) True
  expect "restored joint power defeats joint immunity" revivedPower jointImmunity False
  let electivePrivilege = snapshot [Rule 1 Always (q Privilege (Elective a b))]
  expect "exact elective privilege" electivePrivilege (q Privilege (Elective a b)) True
  expect "elective privilege does not grant component" electivePrivilege (q Privilege a) False
  let jointNegations = Joint (Negate a) (Negate b)
      privilegeOverridden = snapshot [Rule 10 Always (q Privilege (Elective a b)),
                                      Rule 20 Always (q Duty jointNegations)]
  expect "higher joint duty establishes both refraining duties" privilegeOverridden (q Duty jointNegations) True
  expect "higher joint duty defeats exact elective privilege" privilegeOverridden (q Privilege (Elective a b)) False
  let separateDuties = snapshot [Rule 10 Always (q Privilege (Elective a b)),
        Rule 20 Always (q Duty (Negate a)), Rule 21 Always (q Duty (Negate b))]
  expect "separate higher duties defeat elective privilege" separateDuties (q Privilege (Elective a b)) False
  expect "separate higher duties establish the joint" separateDuties (q Duty jointNegations) True
  let partlyDefeatedDuty = snapshot [Rule 10 Always (q Privilege (Elective a b)),
        Rule 20 Always (q Duty jointNegations), Rule 30 Always (q Privilege a)]
  expect "partly defeated duty cannot defeat elective privilege" partlyDefeatedDuty (q Privilege (Elective a b)) True
  expect "other refraining duty remains established" partlyDefeatedDuty (q Duty (Negate b)) True
  let revivedDuty = snapshot [Rule 10 Always (q Privilege (Elective a b)),
        Rule 20 Always (q Duty jointNegations), Rule 30 Always (q Privilege a),
        Rule 40 Always (q Duty (Negate a))]
  expect "revived component restores joint duty" revivedDuty (q Duty jointNegations) True
  expect "restored joint duty defeats elective privilege" revivedDuty (q Privilege (Elective a b)) False
  let electiveDuty = snapshot [Rule 1 Always (q Duty (Elective a b))]
  expect "elective duty stays intact" electiveDuty (q Duty (Elective a b)) True
  expect "elective duty does not establish first alternative" electiveDuty (q Duty a) False
  expect "elective duty does not establish second alternative" electiveDuty (q Duty b) False
  let jointDenial = snapshot [Rule 1 Always (q Privilege (Elective (Negate a) (Negate b))),
                              Rule 2 Always (q Duty a), Rule 3 Always (q Duty b)]
  expect "joint denial leaves first duty intact" jointDenial (q Duty a) True
  expect "joint denial leaves second duty intact" jointDenial (q Duty b) True
  expect "higher component duties defeat exact joint denial" jointDenial (q Duty (Joint a b)) True
  expect "defeated exact joint denial is not established" jointDenial
    (q Privilege (Elective (Negate a) (Negate b))) False
  let dup = snapshot [Rule 1 Always (q Duty a), Rule 1 Never (q Duty b)]
  assert "duplicate priorities" (query dup (q Duty a) == Left (DuplicatePriority "j" 1))
  let cycleCtx = snapshot [Rule 1 (RequireRelation (q Duty b)) (q Duty a),
                           Rule 2 (RequireRelation (q Duty a)) (q Duty b)]
  assert "dependency cycle" (case validate cycleCtx of Left (CyclicDependencies _) -> True; _ -> False)
  let otherPartyDuty = JuralRelation Duty a "charlie" "dana" "j"
      ignoredPartiesCycle = snapshot [Rule 1 (RequireRelation (q Duty a)) (q Power b),
        Rule 2 (RequireRelation (q Power b)) otherPartyDuty]
  assert "prerequisite dependency conservatively ignores parties"
    (case validate ignoredPartiesCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let normalizedPrerequisiteCycle = snapshot [
        Rule 1 (RequireRelation (q Duty (Negate (Negate a)))) (q Power b),
        Rule 2 (RequireRelation (q Power b)) (q Duty a)]
  assert "prerequisite index matches normalized actions"
    (case validate normalizedPrerequisiteCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let defeatCycle = snapshot [Rule 1 Always (q Duty a),
             Rule 2 (RequireRelation (q Duty a)) (q Duty (Negate a))]
  assert "defeat dependency cycle" (case validate defeatCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let jointDefeatCycle = snapshot [Rule 1 Always jointImmunity,
             Rule 2 (RequireRelation jointImmunity) (q Power (Joint a b))]
  assert "joint conflict contributes to defeat dependency cycle"
    (case validate jointDefeatCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let separateJointDefeatCycle = snapshot [Rule 1 Always jointImmunity,
             Rule 2 (RequireRelation jointImmunity) (q Power a), Rule 3 Always (q Power b)]
  assert "separate component support contributes to defeat dependency cycle"
    (case validate separateJointDefeatCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let bundleCycle = snapshot [Rule 1 (RequireRelation (q Duty a)) (q Duty (Joint a b))]
  assert "bundle constituent dependency cycle" (case validate bundleCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let jointDenialCycle = snapshot [Rule 1 (RequireRelation (q Duty (Joint (Negate a) (Negate b))))
                                    (q Privilege (Elective a b))]
  assert "exact joint denial dependency cycle" (case validate jointDenialCycle of Left (CyclicDependencies _) -> True; _ -> False)
  let foreignQ = JuralRelation Duty c "alice" "bob" "other"
  assert "unknown query jurisdiction" (query absent foreignQ == Left (UnknownJurisdiction "other"))
  let foreignRule = snapshot [Rule 1 (RequireRelation foreignQ) (q Duty a)]
  assert "unknown prerequisite jurisdiction" (validate foreignRule == Left (UnknownJurisdiction "other"))
  let other = Jurisdiction "other" 99 (Set.singleton (Rule 1 Always foreignQ))
  expect "cross-jurisdiction prerequisite" (addJurisdiction other foreignRule) (q Duty a) True
  let otherCycle = Jurisdiction "other" 99 (Set.singleton (Rule 1 (RequireRelation (q Duty a)) foreignQ))
  assert "cross-jurisdiction cycle" (case validate (addJurisdiction otherCycle foreignRule) of
    Left (CyclicDependencies _) -> True; _ -> False)
  let missingTarget = addJurisdiction (Jurisdiction "j" 1 (Set.singleton (Rule 1 Always foreignQ))) emptyContext
  assert "conclusion jurisdiction must be registered" (validate missingTarget == Left (UnknownJurisdiction "other"))
  let foreignDutyA = JuralRelation Duty a "alice" "bob" "other"
      noLocalDuty = Jurisdiction "j" 1
        (Set.singleton (Rule 1 (RequireRelation (q Duty a)) (q Power b)))
      foreignOnlyDuty = Jurisdiction "other" 2
        (Set.singleton (Rule 1 (RequireRelation (q Power b)) foreignDutyA))
      separateTargets = addJurisdiction foreignOnlyDuty (addJurisdiction noLocalDuty observedAtoms)
  assert "prerequisite index respects target jurisdiction" (validate separateTargets == Right ())

  let target = Jurisdiction "j" 1 (Set.singleton (Rule 100 Always (q Duty a)))
      higherAuthority = Jurisdiction "statute" 2
        (Set.singleton (Rule 1 Always (q Privilege (Negate a))))
      crossAuthority = addJurisdiction higherAuthority (addJurisdiction target observedAtoms)
  expect "higher jurisdiction outranks higher local rule priority" crossAuthority (q Duty a) False
  expect "higher jurisdiction may deny a relation elsewhere" crossAuthority (q Privilege (Negate a)) True
  let counterpartyImmunity = JuralRelation Immunity a "bob" "alice" "j"
      powerTarget = Jurisdiction "j" 1 (Set.singleton (Rule 100 Always (q Power a)))
      immunityAuthority = Jurisdiction "statute" 2 (Set.singleton (Rule 1 Always counterpartyImmunity))
      crossPower = addJurisdiction immunityAuthority (addJurisdiction powerTarget observedAtoms)
  expect "foreign immunity defeats a local power" crossPower (q Power a) False
  expect "foreign immunity is held by the protected counterparty" crossPower counterpartyImmunity True
  let lowerAuthority = Jurisdiction "statute" 0
        (Set.singleton (Rule 999 Always (q Privilege (Negate a))))
      crossAuthorityReverse = addJurisdiction lowerAuthority (addJurisdiction target observedAtoms)
  expect "lower jurisdiction cannot override with higher local priority" crossAuthorityReverse (q Duty a) True
  let source = Jurisdiction "statute" 2 (Set.singleton (Rule 1 Always (q Power b)))
      targetEmpty = Jurisdiction "j" 1 Set.empty
      sourcedElsewhere = addJurisdiction source (addJurisdiction targetEmpty observedAtoms)
  expect "foreign authority establishes target relation" sourcedElsewhere (q Power b) True
  expect "foreign conclusion stays in target jurisdiction" sourcedElsewhere
    (JuralRelation Power b "alice" "bob" "statute") False

  let tiedTarget = Jurisdiction "j" 3 (Set.singleton (Rule 7 Always (q Duty a)))
      tiedSource = Jurisdiction "statute" 3 (Set.singleton (Rule 7 Always (q Privilege (Negate a))))
      tiedContext = addJurisdiction tiedSource (addJurisdiction tiedTarget observedAtoms)
  assert "conflicting cross-jurisdiction effective-priority tie"
    (validate tiedContext == Left (DuplicateJurisdictionPriority 3))
  let tiedImmunity = Jurisdiction "j" 3 (Set.singleton (Rule 7 Always jointImmunity))
      tiedPower = Jurisdiction "statute" 3 (Set.singleton (Rule 7 Always (q Power (Joint a b))))
      tiedJointPolarity = addJurisdiction tiedPower (addJurisdiction tiedImmunity observedAtoms)
  assert "opposite joint positions cannot tie across authorities"
    (validate tiedJointPolarity == Left (DuplicateJurisdictionPriority 3))
  let tiedPowerA = Jurisdiction "source-a" 3 (Set.singleton (Rule 7 Always (q Power a)))
      tiedPowerB = Jurisdiction "source-b" 3 (Set.singleton (Rule 7 Always (q Power b)))
      partialTie = addJurisdiction tiedPowerA (addJurisdiction tiedImmunity observedAtoms)
      fullTie = addJurisdiction tiedPowerB partialTie
  assert "one equal-ranked jurisdiction is rejected"
    (validate partialTie == Left (DuplicateJurisdictionPriority 3))
  assert "multiple equal-ranked jurisdictions are rejected"
    (validate fullTie == Left (DuplicateJurisdictionPriority 3))
  let localImmunity = Jurisdiction "j" 1 (Set.singleton (Rule 100 Always jointImmunity))
      superiorPower = Jurisdiction "statute" 2 (Set.singleton (Rule 1 Always (q Power (Joint a b))))
      crossJointPower = addJurisdiction superiorPower (addJurisdiction localImmunity observedAtoms)
  expect "higher authority joint power defeats local immunity" crossJointPower jointImmunity False
  expect "higher authority joint power survives local rank" crossJointPower (q Power (Joint a b)) True
  let sourceA = Jurisdiction "source-a" 2 (Set.singleton (Rule 1 Always (q Power a)))
      sourceB = Jurisdiction "source-b" 3 (Set.singleton (Rule 2 Always (q Power b)))
      crossSeparatePowers = addJurisdiction sourceB (addJurisdiction sourceA
        (addJurisdiction localImmunity observedAtoms))
  expect "separate higher authorities defeat local joint immunity" crossSeparatePowers jointImmunity False
  expect "separate higher authorities establish joint power" crossSeparatePowers (q Power (Joint a b)) True
  let tiedJointTarget = Jurisdiction "j" 3 (Set.singleton (Rule 7 Always (q Duty (Joint a b))))
      tiedJointSource = Jurisdiction "statute" 4
        (Set.singleton (Rule 7 Always (q Duty (Negate (Joint a b)))))
      tiedJoint = addJurisdiction tiedJointSource (addJurisdiction tiedJointTarget observedAtoms)
  assert "opposing joint duties across authorities are inconsistent" (case validate tiedJoint of
    Left (InconsistentDuties _ _) -> True; _ -> False)
  let nonconflictingSource = Jurisdiction "statute" 3 (Set.singleton (Rule 7 Always (q Duty b)))
  assert "non-conflicting duplicate jurisdiction priorities are rejected"
    (validate (addJurisdiction nonconflictingSource (addJurisdiction tiedTarget observedAtoms)) ==
      Left (DuplicateJurisdictionPriority 3))
  let sameAuthorityRank = Jurisdiction "statute" 4
        (Set.singleton (Rule 8 Always (q Privilege (Negate a))))
  expect "higher jurisdiction priority overrides local rank"
    (addJurisdiction sameAuthorityRank (addJurisdiction tiedTarget observedAtoms)) (q Duty a) False
  let localBundle = Jurisdiction "j" 1 (Set.singleton (Rule 100 Always (q Duty (Joint a b))))
      foreignWaiver = Jurisdiction "statute" 2
        (Set.singleton (Rule 1 Always (q Privilege (Negate b))))
      superiorRestoration = Jurisdiction "constitution" 3
        (Set.singleton (Rule 1 Always (q Duty b)))
      revivedAcrossAuthorities = addJurisdiction superiorRestoration
        (addJurisdiction foreignWaiver (addJurisdiction localBundle observedAtoms))
  expect "revival across authorities restores component" revivedAcrossAuthorities (q Duty b) True
  expect "revival leaves unrelated component intact" revivedAcrossAuthorities (q Duty a) True
  expect "defeated cross-authority waiver" revivedAcrossAuthorities (q Privilege (Negate b)) False
  let crossCycleSource = Jurisdiction "statute" 2
        (Set.singleton (Rule 1 (RequireRelation (q Duty a)) (q Privilege (Negate a))))
      crossCycle = addJurisdiction crossCycleSource (addJurisdiction target observedAtoms)
  assert "cross-authority defeat-prerequisite cycle" (case validate crossCycle of
    Left (CyclicDependencies _) -> True; _ -> False)
  let localComponent = Jurisdiction "j" 1 (Set.singleton (Rule 100 Always (q Duty a)))
      statutoryExclusion = Jurisdiction "statute" 2
        (Set.singleton (Rule 1 Always (q Privilege (Negate (Joint a b)))))
      superiorComponent = Jurisdiction "constitution" 3 (Set.singleton (Rule 1 Always (q Duty b)))
      crossComponentDefeat = addJurisdiction superiorComponent
        (addJurisdiction statutoryExclusion (addJurisdiction localComponent observedAtoms))
  expect "cross-jurisdiction exclusion and support defeat local component" crossComponentDefeat (q Duty a) False
  expect "cross-jurisdiction defeat preserves superior component" crossComponentDefeat (q Duty b) True
  let inactiveComponent = snapshot [Rule 10 Always (q Duty a), Rule 11 Never (q Duty b),
                                    Rule 20 Always (q Duty (Negate (Joint a b)))]
  assert "one duty is compatible with duty to avoid their conjunction" (validate inactiveComponent == Right ())
  expect "elective opposite does not defeat A alone" inactiveComponent (q Duty a) True
  expect "elective opposite remains established" inactiveComponent (q Duty (Negate (Joint a b))) True
  let inactiveOpponent = snapshot [Rule 10 Always (q Duty a), Rule 11 Always (q Duty b),
                                   Rule 20 Never (q Duty (Negate (Joint a b)))]
  assert "inactive opposing duty causes no inconsistency" (validate inactiveOpponent == Right ())
  expect "joint duty exists when its opponent is inactive" inactiveOpponent (q Duty (Joint a b)) True
  let partiallyWaived = snapshot [Rule 10 Always (q Duty (Negate (Joint a b))),
        Rule 20 Always (q Duty (Joint a b)), Rule 30 Always (q Privilege (Negate b))]
  expect "partly defeated bundle cannot defeat its opposite" partiallyWaived (q Duty (Negate (Joint a b))) True
  expect "partly defeated bundle retains unrelated component" partiallyWaived (q Duty a) True
  expect "partly defeated bundle does not establish joint duty" partiallyWaived (q Duty (Joint a b)) False
  forM_ [(ranks, activeA, activeB, activeExclusion, exclusionType)
        | ranks <- permutations [1, 2, 3]
        , activeA <- [False, True], activeB <- [False, True]
        , activeExclusion <- [False, True], exclusionType <- [Duty, Privilege]] $
    \(ranks, activeA, activeB, activeExclusion, exclusionType) -> case ranks of
      [priorityA, priorityB, priorityExclusion] -> do
        let conditionFor active = if active then Always else Never
            excludedAction = Negate (Joint a b)
            exclusion = q exclusionType excludedAction
            model = snapshot [Rule priorityA (conditionFor activeA) (q Duty a),
                              Rule priorityB (conditionFor activeB) (q Duty b),
                              Rule priorityExclusion (conditionFor activeExclusion) exclusion]
            exclusionEffective = activeExclusion && not
              (activeA && activeB && priorityA > priorityExclusion && priorityB > priorityExclusion)
            expectedA = activeA && not
              (exclusionEffective && priorityExclusion > priorityA && activeB && priorityB > priorityA)
            expectedB = activeB && not
              (exclusionEffective && priorityExclusion > priorityB && activeA && priorityA > priorityB)
            label = show (ranks, activeA, activeB, activeExclusion, exclusionType)
        expect ("priority permutations A " ++ label) model (q Duty a) expectedA
        expect ("priority permutations B " ++ label) model (q Duty b) expectedB
        expect ("priority permutations exclusion " ++ label) model exclusion exclusionEffective
      _ -> error "permutations of three priorities must contain three entries"
  let modelActions = [a, b, Negate a, Joint a b, Negate (Joint a b), Elective a b]
      modelQueries = modelActions ++ [Joint a (Elective a b), Elective (Negate a) (Negate b)]
  forM_ [(first, second, third) | first <- modelActions, second <- modelActions, third <- modelActions] $
    \(first, second, third) -> do
      let model = snapshot [Rule 1 Always (q Duty first), Rule 2 Always (q Duty second),
                            Rule 3 Always (q Duty third)]
      case validate model of
        Left (InconsistentDuties _ _) -> pure ()
        Left unexpected -> error ("Unexpected validation error: " ++ show unexpected)
        Right () -> forM_ modelQueries $ \conduct ->
          case (query model (q Duty conduct), query model (q Duty (Negate conduct))) of
            (Right True, Right True) -> error ("Axiom D violated for " ++ show (first, second, third, conduct))
            (Right _, Right _) -> pure ()
            unexpected -> error ("Unexpected evaluation error: " ++ show unexpected)
  putStrLn "All H-KM3 frontend tests passed."
