module Test (main) where

import Control.Monad (forM_, unless)
import qualified Data.Map.Strict as Map
import HMC.Query (observe, queryAll)
import HMC.Syntax
import qualified Main as Sale

main :: IO ()
main = do
  checkPaymentAndSuspension
  checkTerminationAndConfidentiality
  checkObservationBoundary
  putStrLn "Meat sale observation and queryAll checks passed."

checkPaymentAndSuspension :: IO ()
checkPaymentAndSuspension = do
  opened <- openContract
  expect "The active contract has ordinary delivery and payment duties" opened
    [(Sale.sellerDelivery, T), (Sale.buyerPayment, T), (Sale.buyerLatePayment, N),
     (Sale.sellerSuspension, N), (Sale.buyerResumption, N), (Sale.buyerTermination, N)]

  defaulted <- setFact opened Sale.PaymentObligationBreached True
  expect "Payment default grants suspension power and creates the late-payment duty" defaulted
    [(Sale.sellerDelivery, T), (Sale.buyerLatePayment, T), (Sale.sellerSuspension, T)]
  expect "The original snapshot retains the facts from before default" opened
    [(Sale.buyerLatePayment, N), (Sale.sellerSuspension, N)]

  suspended <- setFact defaulted Sale.DeliverySuspended True
  expect "Observed suspension excuses delivery and leaves confidentiality in effect" suspended
    [(Sale.sellerDelivery, D), (Sale.deliveryExcused, T), (Sale.buyerResumption, N),
     (Sale.buyerTermination, N), (Sale.sellerConfidentiality, T)]

  graceMissed <- setFact suspended Sale.DeliveryDefaultAfterGrace True
  expect "Missing the grace period during lawful suspension leaves P3 dormant" graceMissed
    [(Sale.sellerDelivery, D), (Sale.buyerTermination, N)]
  allegedUnexcused <- setFact graceMissed Sale.DeliveryDelayUnexcused True
  expect "P3 also needs an effective O1 when an unexcused delay is asserted" allegedUnexcused
    [(Sale.sellerDelivery, D), (Sale.buyerTermination, N)]

  fullPayment <- setFact graceMissed Sale.FullPaymentReceived True
  expect "Generic full payment alone leaves the P2 premise unsatisfied" fullPayment
    [(Sale.sellerSuspension, N), (Sale.buyerResumption, N), (Sale.sellerDelivery, D)]
  qualifiedCure <- setFact graceMissed Sale.LatePaymentWithInterestDuringSuspension True
  expect "Qualifying late payment grants P2 while suspension continues" qualifiedCure
    [(Sale.sellerDelivery, D), (Sale.sellerSuspension, N), (Sale.buyerResumption, T),
     (Sale.buyerLatePayment, T), (Sale.buyerTermination, N)]
  resumed <- setFact qualifiedCure Sale.DeliverySuspended False
  expect "Resumption restores O1 and leaves P3 dormant for the earlier excused delay" resumed
    [(Sale.sellerDelivery, T), (Sale.deliveryExcused, N), (Sale.buyerResumption, N),
     (Sale.buyerTermination, N)]

checkTerminationAndConfidentiality :: IO ()
checkTerminationAndConfidentiality = do
  opened <- openContract
  graceMissed <- setFact opened Sale.DeliveryDefaultAfterGrace True
  expect "An effective delivery duty and missed grace still need an unexcused delay" graceMissed
    [(Sale.sellerDelivery, T), (Sale.buyerTermination, N)]
  unexcused <- setFact opened Sale.DeliveryDelayUnexcused True
  expect "An unexcused delay still needs to pass the grace threshold" unexcused
    [(Sale.sellerDelivery, T), (Sale.buyerTermination, N)]
  qualifyingDefault <- setFact graceMissed Sale.DeliveryDelayUnexcused True
  expect "An unexcused default after grace grants P3 without ending the contract" qualifyingDefault
    [(Sale.buyerTermination, T), (Sale.sellerDelivery, T), (Sale.sellerConfidentiality, T)]

  terminated <- setFact qualifyingDefault Sale.ContractInEffect False
  surviving <- setFact terminated Sale.SurvivingConfidentialityApplies True
  expect "Observed termination deactivates ordinary positions and preserves confidentiality" surviving
    [(Sale.sellerDelivery, N), (Sale.buyerPayment, N), (Sale.buyerTermination, N),
     (Sale.sellerConfidentiality, T), (Sale.buyerConfidentiality, T)]
  expired <- setFact surviving Sale.SurvivingConfidentialityApplies False
  expect "Both surviving duties go dormant at observed expiry" expired
    [(Sale.sellerConfidentiality, N), (Sale.buyerConfidentiality, N)]

checkObservationBoundary :: IO ()
checkObservationBoundary = do
  opened <- openContract
  let fact = Sale.factAction Sale.DeliveryDelayUnexcused
      incomplete = opened { observations = Map.delete fact (observations opened) }
  unless (queryAll incomplete == Left (MissingObservations [fact]))
    (fail "A missing finding must remain distinct from an explicit false observation")

  assumedSuspension <- setFact opened Sale.DeliverySuspended True
  expect "A supplied suspension fact takes effect independently of the power available today" assumedSuspension
    [(Sale.sellerDelivery, D), (Sale.sellerSuspension, N), (Sale.buyerTermination, N)]

openContract :: IO Context
openContract = checked (Sale.snapshot [Sale.SellerOwnedGoodsAtFormation, Sale.ContractInEffect])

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
