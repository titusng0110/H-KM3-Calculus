module Test (main) where

import Control.Monad (forM_, unless)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HMC.Query (observe, queryAll)
import HMC.Syntax
import qualified Main as Sale

main :: IO ()
main = do
  checkFactAttribution
  checkRelationAttribution
  checkInstitutionalActions
  checkDeliveryAndCompletion
  checkInstitutionalBreaches
  checkPaymentAndSuspension
  checkTerminationAndConfidentiality
  checkObservationBoundary
  putStrLn "Meat sale observation and queryAll checks passed."

checkFactAttribution :: IO ()
checkFactAttribution = do
  let subjects =
        [ (Sale.SellerOwnedGoodsAtFormation, Sale.seller, Sale.sale)
        , (Sale.SellerDeliveredGoods, Sale.seller, world)
        , (Sale.PaymentDeadlinePassed, world, world)
        , (Sale.BuyerPaidContractPrice, Sale.buyer, world)
        , (Sale.BuyerPaidContractPriceOnTime, Sale.buyer, world)
        , (Sale.BuyerPaidPriceAndInterestLate, Sale.buyer, world)
        , (Sale.LatePaymentWithInterestDuringSuspension, Sale.buyer, Sale.sale)
        , (Sale.SellerExercisedSuspension, Sale.seller, Sale.sale)
        , (Sale.BuyerExercisedResumption, Sale.buyer, Sale.sale)
        , (Sale.DeliveryGracePeriodPassed, world, world)
        , (Sale.DeliveryDelayUnexcused, Sale.seller, Sale.sale)
        , (Sale.BuyerExercisedTermination, Sale.buyer, Sale.sale)
        , (Sale.ConfidentialityPeriodExpired, world, world)
        ]
  unless (map (\(fact, _, _) -> fact) subjects == [minBound .. maxBound])
    (fail "The fact audit must cover every observation")
  forM_ subjects $ \(fact, subject, ground) -> case Sale.factAction fact of
    Atom _ actor grounding | actor == subject && grounding == ground -> pure ()
    deed -> fail ("Incorrect actor or grounding for " ++ show deed)
  unless (Sale.factAction Sale.BuyerPaidContractPrice ==
          Atom "buyer paid the contract price to seller" Sale.buyer world)
    (fail "The payment observation must describe the buyer's payment to the seller")

checkRelationAttribution :: IO ()
checkRelationAttribution = do
  let entries =
        [ (Sale.sellerDelivery, Duty, Sale.seller, Sale.buyer, anyone, world, False)
        , (Sale.buyerPayment, Duty, Sale.buyer, Sale.seller, Sale.buyer, world, False)
        , (Sale.buyerLatePayment, Duty, Sale.buyer, Sale.seller, Sale.buyer, world, False)
        , (Sale.buyerLateInterest, Duty, Sale.buyer, Sale.seller, Sale.buyer, world, False)
        , (Sale.sellerConfidentiality, Duty, Sale.seller, Sale.buyer, Sale.seller, world, True)
        , (Sale.buyerConfidentiality, Duty, Sale.buyer, Sale.seller, Sale.buyer, world, True)
        , (Sale.sellerSuspension, Power, Sale.seller, Sale.buyer, Sale.seller, Sale.sale, False)
        , (Sale.buyerResumption, Power, Sale.buyer, Sale.seller, Sale.buyer, Sale.sale, False)
        , (Sale.buyerTermination, Power, Sale.buyer, Sale.seller, Sale.buyer, Sale.sale, False)
        , (Sale.deliveryExcused, Privilege, Sale.seller, Sale.buyer, anyone, world, True)
        , (Sale.sellerImmunity, Immunity, Sale.seller, Sale.buyer, Sale.buyer, Sale.sale, False)
        , (Sale.buyerImmunity, Immunity, Sale.buyer, Sale.seller, Sale.seller, Sale.sale, False)
        ]
  forM_ entries $ \(relation, kind, party, affected, actor, grounding, negative) -> do
    unless (relationType relation == kind && holder relation == party
         && counterparty relation == affected && jurisdiction relation == Sale.sale)
      (fail ("Incorrect Hohfeldian attribution for " ++ show relation))
    let matches (Atom _ whom whereGrounded) = whom == actor && whereGrounded == grounding
        matches _ = False
        attributed = case action relation of
          Negate deed -> negative && matches deed
          deed -> not negative && matches deed
    unless attributed (fail ("Incorrect deed attribution for " ++ show relation))

deedProbe :: Action -> JuralRelation
deedProbe deed = JuralRelation Privilege deed Sale.buyer Sale.seller Sale.sale

withDeedProbe :: Action -> Context -> Context
withDeedProbe deed context = context
  { jurisdictionRegistry = Map.adjust
      (\authority -> authority
        { rules = Set.insert (Rule 130 (RequireAction deed) (Rel (deedProbe deed))) (rules authority)
        })
      Sale.sale (jurisdictionRegistry context)
  }

expectDeed :: String -> Context -> Action -> TDNU -> IO ()
expectDeed label context deed status =
  expect label (withDeedProbe deed context) [(deedProbe deed, status)]

checkInstitutionalActions :: IO ()
checkInstitutionalActions = do
  let deeds =
        [ (Sale.commencement, Sale.sale), (Sale.contractInEffect, Sale.sale)
        , (Sale.deliverySuspended, Sale.sale), (Sale.deliveryRecorded, Sale.sale)
        , (Sale.saleCompleted, Sale.sale), (Sale.registerTitle, Sale.sale)
        ]
  forM_ deeds $ \(deed, owner) -> case deed of
    Atom _ actor grounding | actor == owner && grounding == Sale.sale -> pure ()
    _ -> fail ("Incorrect institutional action attribution for " ++ show deed)
  unformed <- checked (Sale.snapshot [])
  expect "An unconditional commencement record still needs formation for contract effect"
    (withDeedProbe Sale.commencement unformed)
    [(deedProbe Sale.commencement, T), (Sale.sellerDelivery, N), (Sale.buyerPayment, N)]
  opened <- openContract
  expect "Formation alone activates the contract without an observed contract status" opened
    [(Sale.sellerDelivery, T), (Sale.buyerPayment, T)]
  let produced = [(Sale.contractInEffect, 2), (Sale.deliverySuspended, 3),
                  (Sale.deliveryRecorded, 4), (Sale.saleCompleted, 5),
                  (Sale.paymentBreach, 6), (Sale.deliveryDefault, 7)]
  forM_ produced $ \(deed, priority) -> do
    observed <- checked (observe deed True opened)
    unless (queryAll observed == Left (ContentiousObservation (Sale.sale, priority) deed))
      (fail ("A rule-produced state must not be supplied as an observation: " ++ show deed))

checkDeliveryAndCompletion :: IO ()
checkDeliveryAndCompletion = do
  opened <- openContract
  delivered <- setFact opened Sale.SellerDeliveredGoods True
  expect "Qualifying shipment discharges the delivery duty while payment stays due" delivered
    [(Sale.sellerDelivery, N), (Sale.buyerPayment, T), (Sale.buyerTermination, N)]
  expectDeed "The sale records the seller's physical delivery" delivered Sale.deliveryRecorded T
  expectDeed "Delivery alone leaves the sale incomplete" delivered Sale.saleCompleted N
  expectDeed "Delivery alone does not register title" delivered Sale.registerTitle N

  paidFirst <- setFact opened Sale.BuyerPaidContractPrice True
  expect "The buyer can pay before delivery; delivery stays due" paidFirst
    [(Sale.sellerDelivery, T), (Sale.buyerPayment, N)]
  expectDeed "Payment alone leaves the sale incomplete" paidFirst Sale.saleCompleted N
  expectDeed "Title is a completion postcondition" paidFirst Sale.registerTitle N

  paidAfterDelivery <- setFact delivered Sale.BuyerPaidContractPrice True
  deliveredAfterPayment <- setFact paidFirst Sale.SellerDeliveredGoods True
  forM_ [paidAfterDelivery, deliveredAfterPayment] $ \completed -> do
    expect "Completion closes ordinary positions and keeps confidentiality" completed
      [(Sale.sellerDelivery, N), (Sale.buyerPayment, N), (Sale.buyerLatePayment, N),
       (Sale.sellerSuspension, N), (Sale.buyerTermination, N),
       (Sale.sellerConfidentiality, T), (Sale.buyerConfidentiality, T)]
    expectDeed "Qualifying delivery and timely payment complete the sale" completed Sale.saleCompleted T
    expectDeed "Completion registers title" completed Sale.registerTitle T
  expired <- setFact paidAfterDelivery Sale.ConfidentialityPeriodExpired True
  expect "The survival period can expire after successful completion" expired
    [(Sale.sellerConfidentiality, N), (Sale.buyerConfidentiality, N)]

  defaulted <- setFact delivered Sale.PaymentDeadlinePassed True
  principal <- setFact defaulted Sale.BuyerPaidContractPrice True
  expect "The price alone after breach leaves the late amount due" principal
    [(Sale.buyerPayment, N), (Sale.buyerLatePayment, N), (Sale.buyerLateInterest, T)]
  expectDeed "Price alone after breach does not complete the sale" principal Sale.saleCompleted N
  expectDeed "Price alone after breach does not register title" principal Sale.registerTitle N
  latePaid <- setFact principal Sale.BuyerPaidPriceAndInterestLate True
  expectDeed "Late payment including interest can complete the sale outside suspension" latePaid Sale.saleCompleted T
  expectDeed "Completed late payment registers title" latePaid Sale.registerTitle T

  missed <- setFact delivered Sale.DeliveryGracePeriodPassed True
  allegedDefault <- setFact missed Sale.DeliveryDelayUnexcused True
  expect "Contradictory default findings cannot enable P3 after qualifying delivery" allegedDefault
    [(Sale.sellerDelivery, N), (Sale.buyerTermination, N)]

checkInstitutionalBreaches :: IO ()
checkInstitutionalBreaches = do
  opened <- openContract
  expectDeed "An unpaid price before the deadline is not yet a breach" opened Sale.paymentBreach N
  timely <- setFact opened Sale.BuyerPaidContractPriceOnTime True
  deadlineAfterPayment <- setFact timely Sale.PaymentDeadlinePassed True
  expectDeed "A timely payment prevents a payment breach at the deadline" deadlineAfterPayment Sale.paymentBreach N
  expect "Timely payment leaves no remedial duty" deadlineAfterPayment
    [(Sale.buyerPayment, N), (Sale.buyerLatePayment, N), (Sale.buyerLateInterest, N)]
  missed <- setFact opened Sale.PaymentDeadlinePassed True
  expectDeed "An elapsed deadline without timely payment produces a breach finding" missed Sale.paymentBreach T
  latePrincipal <- setFact missed Sale.BuyerPaidContractPrice True
  expectDeed "Late payment of principal does not undo the missed deadline" latePrincipal Sale.paymentBreach T
  expect "Late principal payment leaves only interest due" latePrincipal
    [(Sale.buyerLatePayment, N), (Sale.buyerLateInterest, T)]

checkPaymentAndSuspension :: IO ()
checkPaymentAndSuspension = do
  opened <- openContract
  expect "The active contract has ordinary delivery and payment duties" opened
    [(Sale.sellerDelivery, T), (Sale.buyerPayment, T), (Sale.buyerLatePayment, N),
     (Sale.sellerSuspension, N), (Sale.buyerResumption, N), (Sale.buyerTermination, N)]

  defaulted <- setFact opened Sale.PaymentDeadlinePassed True
  expect "Payment default grants suspension power and creates the late-payment duty" defaulted
    [(Sale.sellerDelivery, T), (Sale.buyerLatePayment, T), (Sale.sellerSuspension, T)]
  expect "The original snapshot retains the facts from before default" opened
    [(Sale.buyerLatePayment, N), (Sale.sellerSuspension, N)]

  suspended <- recordExercise defaulted Sale.sellerSuspension Sale.SellerExercisedSuspension
  expect "Observed suspension excuses delivery and leaves confidentiality in effect" suspended
    [(Sale.sellerDelivery, D), (Sale.deliveryExcused, T), (Sale.sellerSuspension, N),
     (Sale.buyerResumption, N), (Sale.buyerTermination, N), (Sale.sellerConfidentiality, T)]

  graceMissed <- setFact suspended Sale.DeliveryGracePeriodPassed True
  expect "Missing the grace period during lawful suspension leaves P3 dormant" graceMissed
    [(Sale.sellerDelivery, D), (Sale.buyerTermination, N)]
  expectDeed "The grace milestone alone is not an institutional delivery default" graceMissed Sale.deliveryDefault N
  allegedUnexcused <- setFact graceMissed Sale.DeliveryDelayUnexcused True
  expect "P3 also needs an effective O1 when an unexcused delay is asserted" allegedUnexcused
    [(Sale.sellerDelivery, D), (Sale.buyerTermination, N)]

  priceOnly <- setFact graceMissed Sale.BuyerPaidContractPrice True
  expect "Payment of the price during suspension leaves only interest due and does not enable resumption" priceOnly
    [(Sale.buyerLatePayment, N), (Sale.buyerLateInterest, T), (Sale.buyerResumption, N), (Sale.sellerDelivery, D)]
  lateOutside <- setFact graceMissed Sale.BuyerPaidPriceAndInterestLate True
  expect "Full late payment without the suspension-timing finding leaves P2 dormant" lateOutside
    [(Sale.buyerLatePayment, N), (Sale.buyerResumption, N), (Sale.sellerDelivery, D)]
  timingAlone <- setFact graceMissed Sale.LatePaymentWithInterestDuringSuspension True
  expect "The timing finding alone does not record payment or enable resumption" timingAlone
    [(Sale.buyerLatePayment, T), (Sale.buyerResumption, N)]
  qualifiedCure <- setFact lateOutside Sale.LatePaymentWithInterestDuringSuspension True
  expect "Actual full late payment plus the timing finding grants P2 while suspension continues" qualifiedCure
    [(Sale.sellerDelivery, D), (Sale.sellerSuspension, N), (Sale.buyerResumption, T),
     (Sale.buyerLatePayment, N), (Sale.buyerTermination, N)]
  resumed <- recordExercise qualifiedCure Sale.buyerResumption Sale.BuyerExercisedResumption
  expect "Resumption restores O1 and leaves P3 dormant for the earlier excused delay" resumed
    [(Sale.sellerDelivery, T), (Sale.deliveryExcused, N), (Sale.buyerResumption, N),
     (Sale.buyerTermination, N)]

checkTerminationAndConfidentiality :: IO ()
checkTerminationAndConfidentiality = do
  opened <- openContract
  graceMissed <- setFact opened Sale.DeliveryGracePeriodPassed True
  expect "An effective delivery duty and missed grace still need an unexcused delay" graceMissed
    [(Sale.sellerDelivery, T), (Sale.buyerTermination, N)]
  unexcused <- setFact opened Sale.DeliveryDelayUnexcused True
  expect "An unexcused delay still needs to pass the grace threshold" unexcused
    [(Sale.sellerDelivery, T), (Sale.buyerTermination, N)]
  qualifyingDefault <- setFact graceMissed Sale.DeliveryDelayUnexcused True
  expect "An unexcused default after grace grants P3 without ending the contract" qualifyingDefault
    [(Sale.buyerTermination, T), (Sale.sellerDelivery, T), (Sale.sellerConfidentiality, T)]
  expectDeed "The sale records the qualifying delivery default" qualifyingDefault Sale.deliveryDefault T

  terminated <- recordExercise qualifyingDefault Sale.buyerTermination Sale.BuyerExercisedTermination
  expect "Observed termination stops ordinary positions and preserves confidentiality" terminated
    [(Sale.sellerDelivery, N), (Sale.buyerPayment, N), (Sale.buyerTermination, N),
     (Sale.sellerConfidentiality, T), (Sale.buyerConfidentiality, T),
     (Sale.sellerImmunity, T), (Sale.buyerImmunity, T)]
  expired <- setFact terminated Sale.ConfidentialityPeriodExpired True
  expect "The surviving duties and immunity go dormant at observed expiry" expired
    [(Sale.sellerConfidentiality, N), (Sale.buyerConfidentiality, N),
     (Sale.sellerImmunity, N), (Sale.buyerImmunity, N)]

checkObservationBoundary :: IO ()
checkObservationBoundary = do
  opened <- openContract
  let fact = Sale.factAction Sale.DeliveryDelayUnexcused
      incomplete = opened { observations = Map.delete fact (observations opened) }
  unless (queryAll incomplete == Left (MissingObservations [fact]))
    (fail "A missing finding must remain distinct from an explicit false observation")

  expect "Before a qualifying breach no power of suspension or termination is available" opened
    [(Sale.sellerDelivery, T), (Sale.sellerSuspension, N), (Sale.buyerResumption, N), (Sale.buyerTermination, N)]

recordExercise :: Context -> JuralRelation -> Sale.Fact -> IO Context
recordExercise context power exercise = do
  expect ("Power available before recording exercise: " ++ show power) context [(power, T)]
  setFact context exercise True

openContract :: IO Context
openContract = checked (Sale.snapshot [Sale.SellerOwnedGoodsAtFormation])

setFact :: Context -> Sale.Fact -> Bool -> IO Context
setFact context fact value = checked (observe (Sale.factAction fact) value context)

expect :: String -> Context -> [(JuralRelation, TDNU)] -> IO ()
expect label context expectations = do
  legal <- checked (queryAll context)
  unless (all (/= U) (Map.elems legal)) (fail (label ++ ": queryAll contains an undefined relation"))
  forM_ expectations $ \(relation, expected) -> do
    let actual = Map.lookup relation legal
    unless (actual == Just expected) $
      fail (label ++ ": " ++ show relation ++ " expected " ++ show expected ++ ", received " ++ show actual)

checked :: Either ValidationError a -> IO a
checked = either (fail . show) pure
