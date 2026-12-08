import HKM3Proof.Evaluator
open HKM3

def a : Action := .atom "a" none
def b : Action := .atom "b" (some "alice")
def actions : List Action := [a,b,.negate a,.negate b,.joint a b,.elective a b,
  .negate (.joint a b),.negate (.elective a b),.joint a (.elective b (.negate a))]
def pick (choices : List α) (fallback : α) (number : Nat) : α :=
  (choices[number % choices.length]?).getD fallback
def rel (number : Nat) : JuralRelation :=
  ⟨pick [.duty,.privilege,.power,.immunity] .duty number,
   pick actions a (number / 3), pick ["alice","bob","charlie"] "alice" (number / 7),
   pick ["alice","bob","charlie"] "alice" (number / 11), pick ["j","k"] "j" (number / 13)⟩
def sampleCondition (number : Nat) : Element :=
  match number % 8 with
  | 0 => .always
  | 1 => .never
  | 2 => .requireAction a
  | 3 => .requireAction (.joint a b)
  | 4 => .requireRelation (rel (number / 3))
  | 5 => .notM3 (.requireRelation (rel (number / 5)))
  | 6 => .andK (.requireRelation (rel (number / 7))) (.requireAction b)
  | _ => .orK (.requireRelation (rel (number / 11))) (.requireRelation (rel (number / 17)))
def nextNumber (number : Nat) : Nat := (number * 48271 + 1) % 2147483647
def numbers (seed : Nat) : Nat → List Nat
  | 0 => []
  | count+1 => let next := nextNumber seed; next :: numbers next count
def makeContext (seed : Nat) : Context := Id.run do
  let values := numbers seed 10
  let ruleFor (index : Nat) : Rule :=
    ⟨Int.ofNat (index % 3 + 1), sampleCondition ((values[index*2]?).getD 0), rel ((values[index*2+1]?).getD 0)⟩
  let first : Jurisdiction := ⟨"j",1,ruleSet [ruleFor 0,ruleFor 1,ruleFor 2]⟩
  let second : Jurisdiction := ⟨"k",2,ruleSet [ruleFor 3,ruleFor 4]⟩
  let base := addJurisdiction first (addJurisdiction second emptyContext)
  let withA := (observe a true base).toOption.getD base
  return (observe b true withA).toOption.getD withA
def code : Except ValidationError Bool → String
  | .ok true => "T"
  | .ok false => "F"
  | .error (.duplicatePriority _ _) => "DP"
  | .error (.duplicateJurisdictionPriority _) => "DJ"
  | .error (.unknownJurisdiction _) => "UJ"
  | .error (.cyclicDependencies _) => "CY"
  | .error (.missingObservations _) => "MO"
  | .error (.inconsistentDuties _ _) => "ID"
  | .error (.unavailableDependency _ _) => "INTERNAL"
def main : IO Unit := do
  for offset in List.range 5000 do
    let seed := offset+1
    let ctx := makeContext seed
    for (value,index) in (numbers (seed+20000) 4).zipIdx do
      IO.println (toString seed ++ ":" ++ toString index ++ ":" ++ code (query ctx (rel value)))
