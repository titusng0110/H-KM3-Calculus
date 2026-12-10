# Symboleo meat-sale showcase

This example adapts `meatSaleC` from Sepehr Sharifi, Alireza
Parvizimosaed, Daniel Amyot, Luigi Logrippo, and John Mylopoulos,
*Symboleo: Towards a Specification Language for Legal Contracts*,
IEEE RE 2020, pp. 364–369. The source gives the natural-language
clauses in Table I and the formal contract in Table II.
[DOI](https://doi.org/10.1109/RE48521.2020.00049) ·
[Tables I and II, p. 366](https://www.eiti.uottawa.ca/~luigi/papers/20_RE.pdf#page=3)

EatMart buys one shipment of AAA meat from Great Argentinian Meat
Company. The showcase instantiates the paper's parameters with 1,000 kg
delivered to EatMart's warehouse, a price of CAD 10,000, and five percent
late interest. The remedial payment is CAD 10,500.

## Observed facts

The caller supplies these Boolean findings through `observe`. The
showcase constructs each snapshot by explicitly observing false for
every switch outside that scenario's list of true facts. The caller
establishes the findings on their own timeline, including whether a
payment qualifies, whether the one required shipment meets the quantity,
quality, and destination terms, and whether confidentiality still applies.

| Switch | Meaning when observed true |
| --- | --- |
| `SellerOwnedGoodsAtFormation` | The seller held title when the contract was formed. |
| `ContractInEffect` | The contract's ordinary obligations and powers can operate. |
| `PaymentObligationBreached` | The buyer breached the timely payment obligation. |
| `FullPaymentReceived` | The contractually required amount has been paid in full. |
| `LatePaymentWithInterestDuringSuspension` | Qualifying late payment, including interest, was received during suspension. |
| `DeliverySuspended` | The seller has exercised the suspension power and the delivery duty remains suspended. |
| `DeliveryDefaultAfterGrace` | Delivery missed the ten-day grace period. |
| `DeliveryDelayUnexcused` | The delay offered as grounds for termination is chargeable to the seller. |
| `SurvivingConfidentialityApplies` | The contract has ended and post-termination confidentiality still applies. |

The status of a power describes whether it is available. The caller
records its exercise by changing the relevant fact. For example, clearing
`DeliverySuspended` represents resumption, and clearing
`ContractInEffect` represents the end of the contract.

## Clause mapping

| Symboleo clause | HMC position and trigger |
| --- | --- |
| O1 | Seller's duty to complete the one qualifying warehouse delivery within the delivery period. The seller remains the holder when a carrier delivers. |
| O2 | Buyer's duty to pay the agreed CAD price before the payment deadline. |
| O3 | Buyer's duty to pay principal plus interest once the buyer breaches O2. |
| SO1 and SO2 | Both parties' duties to refrain from disclosing the contract during its term and the applicable survival period. |
| P1 | Seller's power to suspend O1 after payment default while the required amount remains unpaid. |
| P2 | Buyer's power to resume O1 after qualifying late payment during suspension. |
| P3 | Buyer's power to terminate while O1 is effective and an unexcused delivery delay has passed the grace threshold. |

The formation precondition is represented by a seller-ownership fact.
An institutional rule registers title passing to the buyer on observed
full payment, including qualifying late payment during suspension.
The public snapshot query returns the legal positions. The institutional
registration is internal to evaluation. Table II's nonassignment
constraints are modeled as reciprocal immunities against assignment of
contractual obligations and powers.

The showcase follows Table II for P1 and P2. P1 targets the seller's
delivery obligation, while P2 gives the buyer a power to resume it after
the specified late payment. Table I describes the seller's suspension
right more broadly. The confidentiality switch follows Table I's term of
six months **after termination**. Table II's surviving clauses use an
expression referring to activation. The caller determines whether the
chosen survival term applies to the snapshot.

## The delivery-delay loophole

1. EatMart defaults on payment. The seller acquires P1 and exercises it.
2. The caller observes `DeliverySuspended = True`. Rule 90 activates a
   privilege to refrain from delivery, so O1 becomes `D`.
3. The grace period is missed during that excused suspension. The caller
   observes `DeliveryDefaultAfterGrace = True`.

The earlier showcase granted P3 in step 3 because Rule 80 checked only
that the contract was active and the grace-period fact was true. The
snapshot could show O1 defeated and P3 active on the strength of that
same excused delay.

### Where the gap comes from

In the 2020 paper, Table II's P1 suspends the **delivery obligation O1**.
The published P3 guard checks whether qualifying delivery occurred before
the delivery deadline plus ten days. It includes no test of O1's
suspension or of whether the seller's delay was excused. Table I
clause 1.5 separately allows suspension after late payment, and
clause 3.1 sets a minimum delay for termination. The earlier showcase's
active-contract guard could stay true throughout a suspension of O1,
so its Boolean grace-period finding reproduced the gap in that published
guard. This is a drafting gap in the paper's sample protocol. Symboleo's
general statechart semantics distinguish suspension of an individual
obligation from suspension of the whole contract.
[Published contract and statecharts](https://www.eiti.uottawa.ca/~luigi/papers/20_RE.pdf#page=3)

### How the showcase closes it

P3 now requires all three conditions.

| Condition | What it establishes |
| --- | --- |
| `RequireRelation sellerDelivery` | O1 is effective in the current snapshot. The active contract alone is insufficient when Rule 90 defeats delivery. |
| `DeliveryDefaultAfterGrace` | The observed delay reached the contract's termination threshold. |
| `DeliveryDelayUnexcused` | The delay offered as grounds for termination is chargeable to the seller. This is a separate finding about the delay. |

The first check uses the evaluator's resolved O1 status, so suspension
blocks P3 even if both delay switches are true. The separate finding
also prevents an old, excused missed-grace observation from activating
P3 as soon as delivery resumes. The tightened clause makes P3 available
while O1 is effective and the caller has observed an unexcused delay
past the threshold. The example reevaluates those predicates in each
snapshot.

| Snapshot | O1 | P3 |
| --- | --- | --- |
| Grace period missed during suspension | D | N |
| Resumed after delay attributable to the suspension | T | N |
| Effective delivery obligation with an unexcused delay past grace | T | T |

All observations are Boolean. The caller determines when to switch them
on their own timeline. The evaluator derives the status of O1 and P3
from the supplied facts without reading a clock or evaluating dates.
Exercising P3 and the ensuing end of the contract are represented by
subsequent observations.

## Showcase snapshots

| Scenario | Results |
| --- | --- |
| Contract in effect before default | O1 and O2 are `T`. O3 and P1 through P3 are `N`. |
| Buyer defaults on payment | O3 and P1 become `T`. O1 stays `T` until delivery is suspended. |
| Seller exercises P1 | O1 becomes `D` under the suspension exception. |
| Delivery misses the grace period while suspended | O1 stays `D` and P3 stays `N`. |
| Buyer pays principal and interest during suspension | P1 becomes `N` and P2 becomes `T`. Delivery remains excused. |
| Buyer exercises P2 | O1 returns to `T` and P2 becomes `N`. The earlier excused delay leaves P3 at `N`. |
| Unexcused delivery delay passes the grace period while O1 is active | P3 is `T`. |
| Buyer exercises P3 | O1 through O3 and P1 through P3 are `N`. SO1 and SO2 remain `T` while confidentiality survives. |
| Surviving confidentiality expires | Both surviving duties become `N`. |

These statuses track whether the encoded positions apply or are defeated.
The observation that O2 was breached activates O3 while the O2 rule
itself remains applicable at `T` in an active contract. Payment is a
separate observed fact.

## Run the showcase and sanity tests

From `frontend/`:

```sh
cabal run sale-example
cabal test sale-example-tests
```

[Test.hs](Test.hs) runs the observation sequence using `observe` and
`queryAll`. It checks payment default, suspension, late payment,
resumption, effective termination grounds, surviving confidentiality,
and the distinction between an absent observation and an explicit
false one. The regression cases exercise both the original suspension
loophole and the risk of reviving an excused delay after resumption.
