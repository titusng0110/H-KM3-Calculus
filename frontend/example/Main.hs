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
  | ContractInEffect
  | PaymentObligationBreached
  | FullPaymentReceived
  | LatePaymentWithInterestDuringSuspension
  | DeliverySuspended
  | DeliveryDefaultAfterGrace
  | DeliveryDelayUnexcused
  | SurvivingConfidentialityApplies
  deriving (Eq, Enum, Bounded)

sale :: JurisdictionId
sale = "meatSaleC"

buyer, seller :: Agent
buyer = "EatMart"
seller = "Great Argentinian Meat Company"

purchasePrice, interestRate :: Integer
purchasePrice = 10000
interestRate = 5

money :: Integer -> String
money amount = "CAD " ++ show amount

factAction :: Fact -> Action
factAction fact = Atom description sale sale
  where
    description = case fact of
      SellerOwnedGoodsAtFormation -> "seller owned the goods at formation"
      ContractInEffect -> "contract in effect"
      PaymentObligationBreached -> "buyer breached the payment obligation"
      FullPaymentReceived -> "full contract payment received"
      LatePaymentWithInterestDuringSuspension -> "full late payment including interest received during suspension"
      DeliverySuspended -> "delivery obligation suspended"
      DeliveryDefaultAfterGrace -> "delivery missed the ten-day grace period"
      DeliveryDelayUnexcused -> "the seller's delivery delay is unexcused"
      SurvivingConfidentialityApplies -> "post-termination confidentiality applies"

requires :: Fact -> Element
requires = RequireAction . factAction

deliverMeat, payOnTime, payLate, suspendDelivery, resumeDelivery, terminateSale, registerTitle :: Action
deliverMeat = Atom "deliver 1000 kg of AAA meat in one shipment to EatMart's warehouse within the delivery period"
  anyone world
payOnTime = Atom ("pay " ++ money purchasePrice ++ " before the payment deadline") buyer world
payLate = Atom ("pay " ++ money (purchasePrice + purchasePrice * interestRate `div` 100) ++ " including late interest")
  buyer world
suspendDelivery = Atom "suspend the delivery obligation" seller sale
resumeDelivery = Atom "resume the delivery obligation" buyer sale
terminateSale = Atom "terminate the sale for delivery delay" buyer sale
registerTitle = Atom "register title passing from seller to buyer" sale sale

sellerDelivery, buyerPayment, buyerLatePayment, sellerConfidentiality, buyerConfidentiality :: JuralRelation
sellerDelivery = JuralRelation Duty deliverMeat seller buyer sale
buyerPayment = JuralRelation Duty payOnTime buyer seller sale
buyerLatePayment = JuralRelation Duty payLate buyer seller sale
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
  [ Rule 10 active (Rel sellerDelivery)                                       -- O1
  , Rule 20 active (Rel buyerPayment)                                         -- O2
  , Rule 30 (And active paymentDefault) (Rel buyerLatePayment)                 -- O3
  , Rule 40 activeOrSurviving (Rel sellerConfidentiality)                     -- SO1
  , Rule 50 activeOrSurviving (Rel buyerConfidentiality)                       -- SO2
  , Rule 60 (And active (And paymentDefault (Not fullyPaid))) (Rel sellerSuspension) -- P1
  , Rule 70 (And active (And suspended latePaymentDuringSuspension)) (Rel buyerResumption) -- P2
  , Rule 80 terminationGrounds (Rel buyerTermination)                        -- P3
  , Rule 90 (And active suspended) (Rel deliveryExcused)
  , Rule 100 activeOrSurviving (Rel sellerImmunity)
  , Rule 110 activeOrSurviving (Rel buyerImmunity)
  , Rule 120 (And formed fullyPaid) (Act registerTitle)
  ]
  where
    formed = requires SellerOwnedGoodsAtFormation
    active = And formed (requires ContractInEffect)
    activeOrSurviving = And formed (Or (requires ContractInEffect) (requires SurvivingConfidentialityApplies))
    paymentDefault = requires PaymentObligationBreached
    suspended = requires DeliverySuspended
    latePaymentDuringSuspension = requires LatePaymentWithInterestDuringSuspension
    fullyPaid = Or (requires FullPaymentReceived) latePaymentDuringSuspension
    -- O1 must survive defeat now. The past delay also needs its own finding
    -- of unexcused default, so excused days cannot trigger P3 after resumption.
    terminationGrounds = And (RequireRelation sellerDelivery)
      (And (requires DeliveryDefaultAfterGrace) (requires DeliveryDelayUnexcused))

snapshot :: [Fact] -> Either ValidationError Context
snapshot enabled = foldM recordFact initial [minBound .. maxBound]
  where
    initial = Context (Map.singleton sale agreement) Map.empty
    recordFact context fact = observe (factAction fact) (fact `elem` enabled) context

clauses :: [(String, JuralRelation)]
clauses =
  [ ("O1", sellerDelivery), ("O2", buyerPayment), ("O3", buyerLatePayment)
  , ("SO1", sellerConfidentiality), ("SO2", buyerConfidentiality)
  , ("P1", sellerSuspension), ("P2", buyerResumption), ("P3", buyerTermination)
  ]

scenarios :: [(String, [Fact])]
scenarios =
  [ ("Contract in effect", active)
  , ("Buyer defaults on payment", defaulted)
  , ("Seller exercises the suspension power", suspended)
  , ("Delivery grace period missed during suspension", delayedWhileSuspended)
  , ("Buyer pays principal and interest", cured)
  , ("Buyer exercises the resumption power", filter (/= DeliverySuspended) cured)
  , ("Unexcused delivery default after the grace period", active ++ [DeliveryDefaultAfterGrace, DeliveryDelayUnexcused])
  , ("Buyer terminates with confidentiality surviving", formed ++ [SurvivingConfidentialityApplies])
  , ("Surviving confidentiality expires", formed)
  ]
  where
    formed = [SellerOwnedGoodsAtFormation]
    active = ContractInEffect : formed
    defaulted = PaymentObligationBreached : active
    suspended = DeliverySuspended : defaulted
    delayedWhileSuspended = DeliveryDefaultAfterGrace : suspended
    cured = LatePaymentWithInterestDuringSuspension : delayedWhileSuspended

main :: IO ()
main = do
  putStrLn "Symboleo meat sale | seller: Great Argentinian Meat Company | buyer: EatMart"
  putStrLn "O1 delivery, O2 timely payment, O3 late payment, SO1 seller confidentiality, SO2 buyer confidentiality"
  putStrLn "P1 suspend delivery, P2 resume delivery, P3 terminate for delivery delay"
  mapM_ showScenario scenarios
  delayed <- checked (snapshot [SellerOwnedGoodsAtFormation, ContractInEffect,
                               DeliveryDefaultAfterGrace, DeliveryDelayUnexcused])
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
