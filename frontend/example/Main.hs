module Main (main) where

import HKM3
import Control.Monad (foldM)
import qualified Data.Set as Set

seller, buyer :: Agent
seller = "seller"
buyer = "buyer"

delivery, inspection, acceptance, rejection, payment :: Action
delivery   = Atom "deliver-goods" (Just seller)
inspection = Atom "inspect-goods" (Just buyer)
acceptance = Atom "accept-goods" (Just buyer)
rejection  = Atom "reject-goods" (Just buyer)
payment    = Atom "pay-price" (Just buyer)

relation :: HohfeldianType -> Action -> Agent -> Agent -> JuralRelation
relation t a h c = JuralRelation t a h c "sale-contract"

saleContract :: Jurisdiction
saleContract = Jurisdiction "sale-contract" 1 (Set.fromList
  [ Rule 10 Always (relation Duty delivery seller buyer)
  , Rule 20 (RequireAction delivery) (relation Privilege inspection buyer seller)
  , Rule 30 (AndK (RequireAction delivery) (RequireAction inspection))
      (relation Power rejection buyer seller)
  , Rule 40 (AndK (RequireAction delivery) (RequireAction acceptance))
      (relation Duty payment buyer seller)
  ])

main :: IO ()
main = do
  snapshot <- either (ioError . userError . show) pure $
    foldM (\context (observedAction, occurred) -> observe observedAction occurred context)
      (addJurisdiction saleContract emptyContext)
      [(delivery, True), (inspection, True), (acceptance, False)]
  mapM_ (\(label, q) -> putStrLn (label ++ ": " ++ show (query snapshot q)))
    [ ("Delivery duty", relation Duty delivery seller buyer)
    , ("Inspection privilege", relation Privilege inspection buyer seller)
    , ("Rejection power", relation Power rejection buyer seller)
    , ("Payment duty", relation Duty payment buyer seller)
    ]
