module Main where

import Control.Monad (foldM, forM)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import HMC.Query (observe, query, queryAll)
import HMC.Syntax

-- Meat sale protocol from Sharifi et al., Symboleo, Tables I and II.
-- The caller supplies these findings. HMC evaluates one snapshot at a time.
data Fact
  = SellerOwnedGoodsAtFormation
  | SellerDeliveredGoods
  | PaymentDeadlinePassed
  | BuyerPaidContractPrice
  | BuyerPaidContractPriceOnTime
  | BuyerPaidPriceAndInterestLate
  | LatePaymentWithInterestDuringSuspension
  | SellerExercisedSuspension
  | BuyerExercisedResumption
  | DeliveryGracePeriodPassed
  | DeliveryDelayUnexcused
  | BuyerExercisedTermination
  | ConfidentialityPeriodExpired
  deriving (Eq, Enum, Bounded)

sale :: JurisdictionId
sale = "meatSaleC"

buyer, seller :: Agent
buyer = "EatMart"
seller = "Great Argentinian Meat Company"

purchasePrice, interestRate :: Integer
purchasePrice = 10000
interestRate = 5

lateInterest :: Integer
lateInterest = purchasePrice * interestRate `div` 100

money :: Integer -> String
money amount = "CAD " ++ show amount

factAction :: Fact -> Action
factAction fact = case fact of
  SellerOwnedGoodsAtFormation -> finding "seller owned the goods at formation" seller
  SellerDeliveredGoods -> Atom deliveryDescription seller world
  PaymentDeadlinePassed -> Atom "payment deadline has passed" world world
  BuyerPaidContractPrice -> Atom "buyer paid the contract price to seller" buyer world
  BuyerPaidContractPriceOnTime -> Atom "buyer paid the contract price to seller before the payment deadline" buyer world
  BuyerPaidPriceAndInterestLate -> Atom "buyer paid the late amount including interest to seller" buyer world
  LatePaymentWithInterestDuringSuspension -> finding "the buyer's qualifying late payment occurred during suspension" buyer
  SellerExercisedSuspension -> finding "seller validly exercised the suspension power" seller
  BuyerExercisedResumption -> finding "buyer validly exercised the resumption power" buyer
  DeliveryGracePeriodPassed -> Atom "delivery grace period has passed" world world
  DeliveryDelayUnexcused -> finding "the seller's delivery delay is unexcused" seller
  BuyerExercisedTermination -> finding "buyer validly exercised the termination power" buyer
  ConfidentialityPeriodExpired -> Atom "post-termination confidentiality period has expired" world world
  where
    finding description actor = Atom description actor sale

requires :: Fact -> Element
requires = RequireAction . factAction

commencement, contractInEffect, deliverySuspended, deliveryRecorded, saleCompleted, paymentBreach, deliveryDefault :: Action
commencement = Atom "record the sale's commencement" sale sale
contractInEffect = Atom "contract in effect" sale sale
deliverySuspended = Atom "delivery obligation suspended" sale sale
deliveryRecorded = Atom "record qualifying delivery" sale sale
saleCompleted = Atom "record completion of the sale" sale sale
paymentBreach = Atom "record buyer's breach of the payment obligation" sale sale
deliveryDefault = Atom "record seller's unexcused delivery default after the grace period" sale sale

deliveryDescription :: String
deliveryDescription = "deliver 1000 kg of AAA meat in one shipment to EatMart's warehouse within the delivery period"

deliverMeat, payOnTime, payLate, payLateInterest, suspendDelivery, resumeDelivery, terminateSale, registerTitle :: Action
deliverMeat = Atom deliveryDescription anyone world
payOnTime = Atom ("pay " ++ money purchasePrice ++ " before the payment deadline") buyer world
payLate = Atom ("pay " ++ money (purchasePrice + lateInterest) ++ " including late interest") buyer world
payLateInterest = Atom ("pay " ++ money lateInterest ++ " in outstanding late interest") buyer world
suspendDelivery = Atom "suspend the delivery obligation" seller sale
resumeDelivery = Atom "resume the delivery obligation" buyer sale
terminateSale = Atom "terminate the sale for delivery delay" buyer sale
registerTitle = Atom "register title passing from seller to buyer" sale sale

sellerDelivery, buyerPayment, buyerLatePayment, buyerLateInterest, sellerConfidentiality, buyerConfidentiality :: JuralRelation
sellerDelivery = JuralRelation Duty deliverMeat seller buyer sale
buyerPayment = JuralRelation Duty payOnTime buyer seller sale
buyerLatePayment = JuralRelation Duty payLate buyer seller sale
buyerLateInterest = JuralRelation Duty payLateInterest buyer seller sale
sellerConfidentiality = JuralRelation Duty (Negate (Atom "disclose this contract" seller world)) seller buyer sale
buyerConfidentiality = JuralRelation Duty (Negate (Atom "disclose this contract" buyer world)) buyer seller sale

sellerSuspension, buyerResumption, buyerTermination, deliveryExcused, sellerImmunity, buyerImmunity :: JuralRelation
sellerSuspension = JuralRelation Power suspendDelivery seller buyer sale
buyerResumption = JuralRelation Power resumeDelivery buyer seller sale
buyerTermination = JuralRelation Power terminateSale buyer seller sale
deliveryExcused = JuralRelation Privilege (Negate deliverMeat) seller buyer sale
sellerImmunity = JuralRelation Immunity (Atom "assign a contractual obligation or power" buyer sale) seller buyer sale
buyerImmunity = JuralRelation Immunity (Atom "assign a contractual obligation or power" seller sale) buyer seller sale

agreement :: Jurisdiction
agreement = Jurisdiction sale 1 $ Set.fromList
  [ Rule 1 Always (Act commencement)
  , Rule 2 (And openBeforeCompletion (Not completed)) (Act contractInEffect)
  , Rule 3 (And deliveryOutstanding (And (requires SellerExercisedSuspension) (Not resumed))) (Act deliverySuspended)
  , Rule 4 (And openBeforeCompletion (RequireAction deliverMeat)) (Act deliveryRecorded)
  , Rule 5 (And delivered fullyPaid) (Act saleCompleted)
  , Rule 6 (And openBeforeCompletion (And (requires PaymentDeadlinePassed) (Not onTimePayment))) (Act paymentBreach)
  , Rule 7 terminationGrounds (Act deliveryDefault)
  , Rule 10 deliveryOutstanding (Rel sellerDelivery)                         -- O1
  , Rule 20 (And active (And (Not paymentDefault) (Not fullyPaid))) (Rel buyerPayment) -- O2
  , Rule 30 (And lateAmountOutstanding (Not pricePaid)) (Rel buyerLatePayment)       -- O3
  , Rule 31 (And lateAmountOutstanding pricePaid) (Rel buyerLateInterest)         -- O3 balance
  , Rule 40 activeOrSurviving (Rel sellerConfidentiality)                      -- SO1
  , Rule 50 activeOrSurviving (Rel buyerConfidentiality)                       -- SO2
  , Rule 60 suspensionGrounds (Rel sellerSuspension)                          -- P1
  , Rule 70 (And active (And suspended (And lateAmountPaid latePaymentDuringSuspension))) (Rel buyerResumption) -- P2
  , Rule 80 (RequireAction deliveryDefault) (Rel buyerTermination)                         -- P3
  , Rule 90 (And active suspended) (Rel deliveryExcused)
  , Rule 100 activeOrSurviving (Rel sellerImmunity)
  , Rule 110 activeOrSurviving (Rel buyerImmunity)
  , Rule 120 completed (Act registerTitle)
  ]
  where
    formed = requires SellerOwnedGoodsAtFormation
    ended = requires BuyerExercisedTermination
    resumed = requires BuyerExercisedResumption
    openBeforeCompletion = And formed (And (RequireAction commencement) (Not ended))
    completed = RequireAction saleCompleted
    active = RequireAction contractInEffect
    delivered = RequireAction deliveryRecorded
    deliveryOutstanding = And active (Not delivered)
    surviving = And formed (And (Or ended completed) (Not (requires ConfidentialityPeriodExpired)))
    activeOrSurviving = Or active surviving
    paymentDefault = RequireAction paymentBreach
    suspended = RequireAction deliverySuspended
    latePaymentDuringSuspension = requires LatePaymentWithInterestDuringSuspension
    onTimePayment = requires BuyerPaidContractPriceOnTime
    pricePaid = Or (requires BuyerPaidContractPrice) onTimePayment
    timelyPricePaid = And (Not paymentDefault) pricePaid
    lateAmountPaid = requires BuyerPaidPriceAndInterestLate
    fullyPaid = Or timelyPricePaid lateAmountPaid
    lateAmountOutstanding = And active (And paymentDefault (Not fullyPaid))
    suspensionGrounds = And (RequireRelation sellerDelivery) (And paymentDefault (Not fullyPaid))
    -- O1 must survive defeat now. The past delay also needs its own finding
    -- of unexcused default, so excused days cannot trigger P3 after resumption.
    terminationGrounds = And (RequireRelation sellerDelivery)
      (And (requires DeliveryGracePeriodPassed) (requires DeliveryDelayUnexcused))

snapshot :: [Fact] -> Either ValidationError Context
snapshot enabled = foldM recordFact initial [minBound .. maxBound]
  where
    initial = Context (Map.singleton sale agreement) Map.empty
    recordFact context fact = observe (factAction fact) (fact `elem` enabled) context

clauses :: [(String, JuralRelation)]
clauses =
  [ ("O1", sellerDelivery), ("O2", buyerPayment), ("O3", buyerLatePayment), ("interest", buyerLateInterest)
  , ("SO1", sellerConfidentiality), ("SO2", buyerConfidentiality)
  , ("P1", sellerSuspension), ("P2", buyerResumption), ("P3", buyerTermination)
  ]

scenarios :: [(String, [Fact])]
scenarios =
  [ ("Contract in effect", formed)
  , ("Seller delivers; payment remains due", delivered)
  , ("Buyer pays the price; delivery remains due", pricePaid)
  , ("Delivery and full payment complete the sale", completed)
  , ("Buyer defaults on payment", defaulted)
  , ("Buyer pays the price late; interest remains due", BuyerPaidContractPrice : defaulted)
  , ("Seller delivers and buyer pays the late amount including interest", lateCompletion)
  , ("Seller exercises the suspension power", suspended)
  , ("Delivery grace period missed during suspension", delayedWhileSuspended)
  , ("Buyer pays principal and interest", cured)
  , ("Buyer exercises the resumption power", BuyerExercisedResumption : cured)
  , ("Unexcused delivery default after the grace period", qualifyingDelay)
  , ("Buyer terminates with confidentiality surviving", terminated)
  , ("Surviving confidentiality expires", ConfidentialityPeriodExpired : terminated)
  ]
  where
    formed = [SellerOwnedGoodsAtFormation]
    delivered = SellerDeliveredGoods : formed
    pricePaid = BuyerPaidContractPriceOnTime : formed
    completed = SellerDeliveredGoods : pricePaid
    defaulted = PaymentDeadlinePassed : formed
    lateCompletion = BuyerPaidPriceAndInterestLate : SellerDeliveredGoods : defaulted
    suspended = SellerExercisedSuspension : defaulted
    delayedWhileSuspended = DeliveryGracePeriodPassed : suspended
    cured = LatePaymentWithInterestDuringSuspension : BuyerPaidPriceAndInterestLate : delayedWhileSuspended
    qualifyingDelay = DeliveryGracePeriodPassed : DeliveryDelayUnexcused : formed
    terminated = BuyerExercisedTermination : qualifyingDelay

main :: IO ()
main = do
  putStrLn "Symboleo meat sale | seller: Great Argentinian Meat Company | buyer: EatMart"
  putStrLn "O1 delivery, O2 timely payment, O3 late payment, interest remaining late interest, SO1 seller confidentiality, SO2 buyer confidentiality"
  putStrLn "P1 suspend delivery, P2 resume delivery, P3 terminate for delivery delay"
  mapM_ showScenario scenarios
  delayed <- checked (snapshot [SellerOwnedGoodsAtFormation, DeliveryGracePeriodPassed, DeliveryDelayUnexcused])
  termination <- checked (query delayed buyerTermination)
  putStrLn ("Targeted query for P3 after unexcused delivery default = " ++ show termination)
  where
    checked :: Either ValidationError a -> IO a
    checked = either (fail . show) pure

    showScenario (label, facts) = do
      context <- checked (snapshot facts)
      legal <- checked (queryAll context)
      statuses <- forM clauses $ \(name, relation) ->
        case Map.lookup relation legal of
          Just result -> pure (name ++ "=" ++ show result)
          Nothing -> fail ("Missing contract clause " ++ name)
      putStrLn (label ++ ": " ++ unwords statuses)
