import HKM3Proof.Evaluator

namespace HKM3.Tests
open HKM3

private instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq first second := match first, second with
    | .ok a, .ok b => a == b
    | .error a, .error b => a == b
    | _, _ => false

private def a : Action := .atom "a" none
private def b : Action := .atom "b" none
private def c : Action := .atom "c" none
private def q (kind : HohfeldianType) (action : Action) : JuralRelation :=
  ⟨kind, action, "alice", "bob", "j"⟩
private def context (rules : List Rule) : Context :=
  addJurisdiction ⟨"j", 1, ruleSet rules⟩ emptyContext
private def req (priority : Int) (condition : Element) (kind : HohfeldianType) (action : Action) : Rule :=
  ⟨priority, condition, q kind action⟩
private def observed (action : Action) (value : Bool) (ctx : Context) : Context :=
  (observe action value ctx).toOption.getD ctx

#guard equivalentAction (.joint a (.joint b a)) (.joint b a)
#guard equivalentAction (.negate (.joint a b)) (.elective (.negate a) (.negate b))
#guard equivalentAction (.negate (.negate a)) a
#guard !equivalentAction a (.negate a)
#guard match observe (.joint a b) true emptyContext with | .error _ => true | _ => false

private def unobservedConclusion := context [req 1 .always .duty a]
#guard query unobservedConclusion (q .duty a) == .ok true
private def missing := context [req 1 (.requireAction (.negate (.joint a b))) .duty c]
#guard validate missing == .error (.missingObservations [a, b])
private def trigger := context [req 1 (.requireAction a) .duty b]
#guard query (observed a false trigger) (q .duty b) == .ok false
#guard query (observed a true trigger) (q .duty b) == .ok true

private def privilege := context [req 1 .always .privilege a]
#guard query privilege (q .privilege a) == .ok true
#guard query privilege (q .duty (.negate a)) == .ok false
#guard query (context []) (q .privilege a) == .ok false
#guard query (context []) (q .duty (.negate a)) == .ok false

private def revived := context [req 1 .always .duty a, req 2 .always .duty (.negate a), req 3 .always .privilege a]
#guard query revived (q .duty a) == .ok true
#guard query revived (q .duty (.negate a)) == .ok false

private def bundled := context [req 1 .always .duty (.joint a b)]
#guard query bundled (q .duty a) == .ok true
#guard query bundled (q .duty b) == .ok true
#guard query bundled (q .duty (.joint a b)) == .ok true
#guard query bundled (q .duty (.elective a b)) == .ok false
private def elective := context [req 1 .always .duty (.elective a b)]
#guard query elective (q .duty (.elective a b)) == .ok true
#guard query elective (q .duty a) == .ok false

private def zombie := context [req 10 .always .duty a,
  req 15 .always .privilege (.negate (.joint a b)), req 20 .always .duty b]
#guard query zombie (q .duty a) == .ok false
#guard query zombie (q .duty b) == .ok true
#guard query zombie (q .duty (.joint a b)) == .ok false
private def lowExclusion := context [req 5 .always .duty (.negate (.joint a b)),
  req 10 .always .duty a, req 20 .always .duty b]
#guard query lowExclusion (q .duty (.joint a b)) == .ok true
#guard query lowExclusion (q .duty (.negate (.joint a b))) == .ok false
private def highExclusion := context [req 10 .always .duty a, req 12 .always .duty b,
  req 20 .always .duty (.negate (.joint a b))]
#guard query highExclusion (q .duty a) == .ok false
#guard query highExclusion (q .duty b) == .ok true
#guard query highExclusion (q .duty (.negate (.joint a b))) == .ok true
private def nestedExclusion := context [req 10 .always .duty a, req 12 .always .duty b,
  req 20 .always .duty (.joint (.negate (.joint a b)) c)]
#guard query nestedExclusion (q .duty a) == .ok false
#guard query nestedExclusion (q .duty b) == .ok true
#guard query nestedExclusion (q .duty c) == .ok true
private def lowNestedExclusion := context [req 5 .always .duty (.joint (.negate (.joint a b)) c),
  req 10 .always .duty a, req 12 .always .duty b]
#guard query lowNestedExclusion (q .duty (.negate (.joint a b))) == .ok false
#guard query lowNestedExclusion (q .duty c) == .ok true

private def priorityCases : List (Int × Int × Int) :=
  [(1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 3, 1), (3, 1, 2), (3, 2, 1)]

private def priorityCaseCorrect (priorities : Int × Int × Int) (activeA activeB activeExclusion : Bool)
    (exclusionType : HohfeldianType) : Bool :=
  let (priorityA, priorityB, priorityExclusion) := priorities
  let conditionFor (active : Bool) : Element := if active then .always else .never
  let exclusion := q exclusionType (.negate (.joint a b))
  let model := context [req priorityA (conditionFor activeA) .duty a,
    req priorityB (conditionFor activeB) .duty b, ⟨priorityExclusion, conditionFor activeExclusion, exclusion⟩]
  let exclusionEffective := activeExclusion &&
    !(activeA && activeB && decide (priorityA > priorityExclusion) && decide (priorityB > priorityExclusion))
  let expectedA := activeA &&
    !(exclusionEffective && decide (priorityExclusion > priorityA) && activeB && decide (priorityB > priorityA))
  let expectedB := activeB &&
    !(exclusionEffective && decide (priorityExclusion > priorityB) && activeA && decide (priorityA > priorityB))
  query model (q .duty a) == .ok expectedA &&
  query model (q .duty b) == .ok expectedB &&
  query model exclusion == .ok exclusionEffective

#guard priorityCases.all fun priorities =>
  [false, true].all fun activeA =>
    [false, true].all fun activeB =>
      [false, true].all fun activeExclusion =>
        [HohfeldianType.duty, .privilege].all fun kind =>
          priorityCaseCorrect priorities activeA activeB activeExclusion kind

private def jointImmunity : JuralRelation := ⟨.immunity, .joint a b, "bob", "alice", "j"⟩
private def separatePowers := context [⟨10, .always, jointImmunity⟩,
  req 20 .always .power a, req 21 .always .power b]
#guard query separatePowers jointImmunity == .ok false
#guard query separatePowers (q .power (.joint a b)) == .ok true
private def onePower := context [⟨10, .always, jointImmunity⟩, req 20 .always .power a]
#guard query onePower jointImmunity == .ok true
#guard query onePower (q .power a) == .ok true
private def immunityA : JuralRelation := ⟨.immunity, a, "bob", "alice", "j"⟩
private def partlyDefeatedPowers := context [⟨10, .always, jointImmunity⟩,
  req 20 .always .power a, req 21 .always .power b, ⟨30, .always, immunityA⟩]
#guard query partlyDefeatedPowers jointImmunity == .ok true
#guard query partlyDefeatedPowers (q .power a) == .ok false
#guard query partlyDefeatedPowers (q .power b) == .ok true
private def powerZombie := context [req 10 .always .power a, ⟨15, .always, jointImmunity⟩,
  req 20 .always .power b]
#guard query powerZombie (q .power a) == .ok false
#guard query powerZombie (q .power b) == .ok true
#guard query powerZombie jointImmunity == .ok true

private def crossSource := addJurisdiction
  ⟨"statute", 2, ruleSet [req 1 .always .privilege (.negate a)]⟩
  (context [req 100 .always .duty a])
#guard query crossSource (q .duty a) == .ok false
#guard query crossSource (q .privilege (.negate a)) == .ok true

private def duplicateRules := context [req 1 .always .duty a, req 1 .never .duty b]
#guard validate duplicateRules == .error (.duplicatePriority "j" 1)
private def duplicateAuthorities := addJurisdiction ⟨"a", 5, ruleSet []⟩
  (addJurisdiction ⟨"b", 5, ruleSet []⟩ emptyContext)
#guard validate duplicateAuthorities == .error (.duplicateJurisdictionPriority 5)
private def cycle := context [req 1 (.requireRelation (q .duty b)) .duty a,
  req 2 (.requireRelation (q .duty a)) .duty b]
#guard match validate cycle with | .error (.cyclicDependencies _) => true | _ => false
private def d : Action := .atom "d" none
private def twoCycles := context [req 1 (.requireRelation (q .duty b)) .duty a,
  req 2 (.requireRelation (q .duty a)) .duty b,
  req 3 (.requireRelation (q .duty d)) .duty c,
  req 4 (.requireRelation (q .duty c)) .duty d]
#guard validate twoCycles == .error (.cyclicDependencies [("j", 3), ("j", 4)])
private def symmetricDefeatCycle := context [req 10 .always .duty a,
  req 15 .always .privilege (.negate (.joint a b)),
  req 20 (.requireRelation (q .duty a)) .duty b]
#guard match validate symmetricDefeatCycle with | .error (.cyclicDependencies _) => true | _ => false
private def bundledInconsistency := context [req 10 .always .duty (.joint a b),
  req 20 .always .duty (.negate (.joint a b))]
#guard match validate bundledInconsistency with | .error (.inconsistentDuties _ _) => true | _ => false

private def delivery : Action := .atom "deliver-goods" (some "seller")
private def inspection : Action := .atom "inspect-goods" (some "buyer")
private def acceptance : Action := .atom "accept-goods" (some "buyer")
private def rejection : Action := .atom "reject-goods" (some "buyer")
private def payment : Action := .atom "pay-price" (some "buyer")
private def saleRelation (kind : HohfeldianType) (action : Action) (holder counterparty : String) : JuralRelation :=
  ⟨kind, action, holder, counterparty, "sale-contract"⟩
private def saleContract : Jurisdiction := ⟨"sale-contract", 1, ruleSet [
  ⟨10, .always, saleRelation .duty delivery "seller" "buyer"⟩,
  ⟨20, .requireAction delivery, saleRelation .privilege inspection "buyer" "seller"⟩,
  ⟨30, .andK (.requireAction delivery) (.requireAction inspection), saleRelation .power rejection "buyer" "seller"⟩,
  ⟨40, .andK (.requireAction delivery) (.requireAction acceptance), saleRelation .duty payment "buyer" "seller"⟩]⟩
private def saleSnapshot := observed acceptance false (observed inspection true
  (observed delivery true (addJurisdiction saleContract emptyContext)))
#guard query saleSnapshot (saleRelation .duty delivery "seller" "buyer") == .ok true
#guard query saleSnapshot (saleRelation .privilege inspection "buyer" "seller") == .ok true
#guard query saleSnapshot (saleRelation .power rejection "buyer" "seller") == .ok true
#guard query saleSnapshot (saleRelation .duty payment "buyer" "seller") == .ok false

end HKM3.Tests
