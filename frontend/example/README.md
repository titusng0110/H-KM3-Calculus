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

The caller supplies these Boolean facts through `observe`. Each scenario
supplies false for facts outside its list of true observations. The actor
identifies who performed the deed or whose conduct the contract finding
concerns. Grounding `World` is used for physical delivery, payment, and
the passage of time. Findings of valid exercise and payment during suspension are grounded
in `meatSaleC`. The sale determines and records breaches.

| Observation | Actor | Grounding | Meaning when true |
| --- | --- | --- | --- |
| `SellerOwnedGoodsAtFormation` | Seller | Sale | The seller owned the goods at formation. |
| `SellerDeliveredGoods` | Seller | World | The seller made the qualifying single shipment to the buyer's warehouse within the delivery period. |
| `PaymentDeadlinePassed` | World | World | The payment deadline has elapsed. |
| `BuyerPaidContractPrice` | Buyer | World | The buyer paid the contract price to the seller. |
| `BuyerPaidContractPriceOnTime` | Buyer | World | The buyer paid that price before the payment deadline. |
| `BuyerPaidPriceAndInterestLate` | Buyer | World | The buyer paid the late amount, covering the price and accrued interest. |
| `LatePaymentWithInterestDuringSuspension` | Buyer | Sale | The qualifying late payment occurred during suspension. The physical payment is a separate observation. |
| `SellerExercisedSuspension` | Seller | Sale | The seller validly exercised P1. |
| `BuyerExercisedResumption` | Buyer | Sale | The buyer validly exercised P2. |
| `DeliveryGracePeriodPassed` | World | World | The delivery grace period has elapsed. |
| `DeliveryDelayUnexcused` | Seller | Sale | The seller is answerable for the delay offered as grounds for termination. |
| `BuyerExercisedTermination` | Buyer | Sale | The buyer validly exercised P3. |
| `ConfidentialityPeriodExpired` | World | World | The post-termination confidentiality period has elapsed. |

The caller records a **valid exercise** after checking the corresponding
power in the snapshot before exercise. These observations represent the
results of that earlier step. The evaluator uses them to derive current
effect and suspension in the next snapshot, including when the exercise
itself makes the current power dormant.

## Institutional actions

| Rule | Emitted deed | Actor | Grounding | Trigger |
| --- | --- | --- | --- | --- |
| 1 | Record the sale's commencement | Sale | Sale | `Always` |
| 2 | Contract in effect | Sale | Sale | Commencement and ownership at formation, with the sale neither terminated nor completed |
| 3 | Delivery obligation suspended | Sale | Sale | Delivery is outstanding under the operative contract, following valid suspension and pending resumption |
| 4 | Record qualifying delivery | Sale | Sale | A qualifying physical delivery under the formed contract before valid termination |
| 5 | Record completion of the sale | Sale | Sale | Qualifying delivery is recorded and the contract amount due has been paid in full |
| 6 | Record buyer's breach of the payment obligation | Sale | Sale | The payment deadline has passed under the formed contract before valid termination, without timely payment |
| 7 | Record seller's unexcused delivery default after the grace period | Sale | Sale | O1 is active, the delivery grace period has passed, and the seller's delay is unexcused |
| 120 | Register title passing from seller to buyer | Sale | Sale | The sale is complete |

A seller's delivery is an external fact, distinct from the sale's record
of that delivery. Recording delivery discharges O1. If payment is still
due, the applicable payment duty remains active. Receipt of the whole
amount due closes the contract once delivery is also recorded. Title
registration implements Table II's ownership postcondition at that
completion. Table I requires full payment before title passes. A buyer
who pays before delivery still has a live claim to delivery.

The unconditional rule records commencement. A second rule determines
whether the sale currently operates. Valid termination or successful
completion blocks contract effect. Effect, suspension, delivery recording,
completion, breach findings, and title registration are institutional
emissions by the sale. The validation tests reject external observations for those deeds.

## Clause mapping

| Rule | HMC position | Actor and grounding of the action | Trigger |
| --- | --- | --- | --- |
| 10 · O1 | Seller's delivery duty | Anyone · World | Contract in effect and qualifying delivery outstanding |
| 20 · O2 | Buyer's timely payment duty | Buyer · World | Contract in effect, before a payment breach and with the price unpaid |
| 30 and 31 · O3 | Buyer's duty to pay CAD 10,500 including interest, or the remaining CAD 500 if the buyer already paid the price | Buyer · World | Contract in effect, the payment-breach deed is present, and the full late amount is still unpaid |
| 40 and 50 · SO1 and SO2 | Each party's duty to refrain from disclosure | The respective party · World | Contract in effect, or a terminated or completed sale with the survival period still open |
| 60 · P1 | Seller's power to suspend delivery | Seller · Sale | O1 is active, payment was breached, and the full amount remains unpaid |
| 70 · P2 | Buyer's power to resume delivery | Buyer · Sale | Contract in effect, delivery suspended, full late payment observed in World, and the finding that it occurred during suspension |
| 80 · P3 | Buyer's power to terminate for delivery delay | Buyer · Sale | The institutional delivery-default deed from Rule 7 is present |
| 90 | Seller's privilege to refrain from delivery | Dual of O1's Anyone · World delivery | Contract in effect and the institutional suspension deed is present |
| 100 and 110 | Reciprocal immunities against assignment | The opposing party · Sale | Contract in effect, or an obligation survives the end of the sale |

O1 places liability on the seller while permitting a carrier to perform the
physical delivery. The seller's suspension privilege covers the dual of that
same delivery action. Buyer payment and disclosure are physical actions.
Suspension, resumption, termination, assignment, and title registration
have contractual effect and are grounded in the sale. The immunity holder
is the counterparty of the party attempting the assignment.

The example uses Table II's suspension of O1 and the buyer's resumption
power. The late-payment duty represents the unpaid balance of Table II's
late amount. Once the buyer pays the CAD 10,000 price late, Rule 31
requires only the CAD 500 interest so the principal is not charged twice. Table I describes the seller's suspension right more broadly.
The confidentiality period follows Table I's six months after termination.
Table II uses an expression referring to activation. The expiry finding
supplies whether the chosen period has elapsed without introducing a clock.

## The delivery-delay loophole

1. EatMart defaults on payment. The seller acquires P1 and exercises it.
2. The caller observes `SellerExercisedSuspension = True`. Rule 3 emits
   the suspension deed and Rule 90 activates the privilege to refrain,
   so O1 becomes `D`.
3. The grace period is missed during that excused suspension. The caller
   observes `DeliveryGracePeriodPassed = True`.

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

Rule 7 records delivery default for P3 when all three conditions hold.

| Condition | What it establishes |
| --- | --- |
| `RequireRelation sellerDelivery` | O1 is effective in the current snapshot. The active contract alone is insufficient when Rule 90 defeats delivery. |
| `DeliveryGracePeriodPassed` | The contract's delivery grace period has elapsed. |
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
| Seller makes the qualifying delivery | The sale records delivery. O1 and P3 are `N`, and O2 stays `T` while unpaid. |
| Buyer pays the price on time before delivery | O2 is `N`. O1 stays `T` until the qualifying delivery is recorded. |
| Qualifying delivery and full payment are recorded | The sale records completion and title. Ordinary duties and powers are `N`, and confidentiality survives. |
| Payment deadline passes without timely payment | The sale records the breach. O2 becomes `N` and O3 becomes `T`. P1 is `T` while delivery is outstanding. |
| Buyer pays the price late | The full late-payment duty gives way to the CAD 500 interest balance. |
| Seller exercises P1 | The suspension deed is emitted, O1 becomes `D`, and P1 becomes `N`. |
| Delivery misses the grace period while suspended | O1 stays `D` and P3 stays `N`. |
| Buyer pays principal and interest during suspension | P1 becomes `N` and P2 becomes `T`. Delivery remains excused. |
| Buyer exercises P2 | The suspension deed stops firing, O1 returns to `T`, and P2 becomes `N`. The earlier excused delay leaves P3 at `N`. |
| Unexcused delivery delay passes the grace period while O1 is active | P3 is `T`. |
| Buyer exercises P3 | Contract effect stops. O1 through O3 and P1 through P3 are `N`. SO1 and SO2 remain `T` while confidentiality survives. |
| Surviving confidentiality expires | Both surviving duties become `N`. |

These statuses track whether the encoded positions apply or are defeated.
A missed payment deadline produces a breach deed, closes the timely-duty
condition, and activates the appropriate late balance. Physical performance stays separate from
the institutional deeds that acknowledge it.

## Run the showcase and sanity tests

From `frontend/`:

```sh
cabal run sale-example
cabal test sale-example-tests
```

[Test.hs](Test.hs) runs the observation sequence using `observe` and
`queryAll`. It checks payment default, suspension, late payment,
resumption, effective termination grounds, surviving confidentiality,
the attribution of every input and relation, and the distinction between an
absent observation and an explicit false one. The tests also check
that rule-produced states reject external observations, qualifying
delivery leaves unpaid amounts due, payment alone leaves delivery due,
and title registers at completion after both performances. Excused
delays do not enable termination during or after suspension. Before
recording an exercise in a legal scenario, the test checks that the
corresponding power is active in the preceding snapshot.
