import HMCProof.DefeatSoundness

namespace HMC

/-- Executable certificate about the final state and the planner's complete
    conflict groups. It is separate from the query implementation. -/
def conflictFree (groups : List (List JuralRelation)) (state : LegalState) : Bool :=
  groups.all fun group => !(group.all fun position => decide (state.lookup position = some .t))

theorem conflictFree_sound (groups : List (List JuralRelation)) (state : LegalState)
    (certificate : conflictFree groups state = true) {group : List JuralRelation}
    (known : group ∈ groups) :
    ¬ (∀ member ∈ group, state.lookup member = some .t) := by
  intro active
  have forbidden : group.all (fun position => decide (state.lookup position = some .t)) = true :=
    List.all_eq_true.mpr fun member included => decide_eq_true (active member included)
  have broken := List.all_eq_true.mp certificate group known
  simp [forbidden] at broken

theorem conflictFree_complete (groups : List (List JuralRelation)) (state : LegalState)
    (sound : ∀ group ∈ groups, ¬ (∀ member ∈ group, state.lookup member = some .t)) :
    conflictFree groups state = true := by
  apply List.all_eq_true.mpr
  intro group known
  cases h : group.all (fun position => decide (state.lookup position = some .t)) with
  | false => simp
  | true =>
    exfalso
    apply sound group known
    intro member included
    exact of_decide_eq_true (List.all_eq_true.mp h member included)

theorem declared_opposition_is_indexed (rules : List SourcedRule)
    (source : SourcedRule) (position : JuralRelation) (group : List JuralRelation)
    (registered : source ∈ rules) (declared : position ∈ source.declaredComponents)
    (opposes : group ∈ incompatibilities position) : group ∈ conflictGroups rules :=
  (mem_sortDistinct _ _).mpr
    (List.mem_flatMap.mpr ⟨source, registered, List.mem_flatMap.mpr ⟨position, declared, opposes⟩⟩)

theorem certified_unordered_pair_exclusive (groups : List (List JuralRelation)) (state : LegalState)
    (certificate : conflictFree groups state = true) {first second : JuralRelation}
    (opposition : sortDistinct [first, second] ∈ groups) :
    ¬ (state.lookup first = some .t ∧ state.lookup second = some .t) := by
  intro both
  apply conflictFree_sound groups state certificate opposition
  intro member included
  have pair := (mem_sortDistinct _ _).mp included
  simp at pair
  rcases pair with rfl | rfl
  · exact both.1
  · exact both.2

theorem power_immunity_exclusive (rules : List SourcedRule) (state : LegalState)
    (source : SourcedRule) (action : Action) (actor affected : Agent) (target : JurisdictionId)
    (canonical : normalizeAction action = action) (registered : source ∈ rules)
    (declared : (⟨.power, action, actor, affected, target⟩ : JuralRelation) ∈ source.declaredComponents)
    (certificate : conflictFree (conflictGroups rules) state = true) :
    ¬ (state.lookup ⟨.power, action, actor, affected, target⟩ = some .t ∧
       state.lookup ⟨.immunity, action, affected, actor, target⟩ = some .t) := by
  apply certified_unordered_pair_exclusive _ state certificate
  apply declared_opposition_is_indexed rules source _ _ registered declared
  simp [incompatibilities, relationComponents, normalizeRelation, canonical]

theorem duty_to_refrain_privilege_exclusive (rules : List SourcedRule) (state : LegalState)
    (source : SourcedRule) (action refrain : Action) (actor affected : Agent)
    (target : JurisdictionId) (registered : source ∈ rules)
    (declared : (⟨.privilege, action, actor, affected, target⟩ : JuralRelation) ∈ source.declaredComponents)
    (opposite : relationComponents ⟨.duty, dual action, actor, affected, target⟩ =
      [⟨.duty, refrain, actor, affected, target⟩])
    (certificate : conflictFree (conflictGroups rules) state = true) :
    ¬ (state.lookup ⟨.privilege, action, actor, affected, target⟩ = some .t ∧
       state.lookup ⟨.duty, refrain, actor, affected, target⟩ = some .t) := by
  apply certified_unordered_pair_exclusive _ state certificate
  apply declared_opposition_is_indexed rules source _ _ registered declared
  simp [incompatibilities, opposite]

theorem certified_opposites_exclusive (groups : List (List JuralRelation)) (state : LegalState)
    (certificate : conflictFree groups state = true) {first second : JuralRelation}
    (opposition : [first, second] ∈ groups) :
    ¬ (state.lookup first = some .t ∧ state.lookup second = some .t) := by
  intro both
  apply conflictFree_sound groups state certificate opposition
  intro member included
  simp at included
  rcases included with rfl | rfl
  · exact both.1
  · exact both.2

theorem certified_query_opposites_exclusive (context : Context) (first second : JuralRelation)
    (firstComponent secondComponent : JuralRelation) (state : LegalState)
    (result : queryAll context = .ok state)
    (firstScope : validateRelationScope context first = .ok ())
    (secondScope : validateRelationScope context second = .ok ())
    (firstAtomic : relationComponents first = [firstComponent])
    (secondAtomic : relationComponents second = [secondComponent])
    (certificate : conflictFree (conflictGroups (sources context)) state = true)
    (opposition : [firstComponent, secondComponent] ∈ conflictGroups (sources context)) :
    ¬ (query context first = .ok .t ∧ query context second = .ok .t) := by
  rw [query_agrees_with_snapshot context first firstComponent state result firstScope firstAtomic,
      query_agrees_with_snapshot context second secondComponent state result secondScope secondAtomic]
  intro both
  apply certified_opposites_exclusive _ state certificate opposition
  constructor
  · cases entry : state.lookup firstComponent with
    | none => simp [entry] at both
    | some status => simpa [entry] using both.1
  · cases entry : state.lookup secondComponent with
    | none => simp [entry] at both
    | some status => simpa [entry] using both.2

theorem certified_negative_position_excludes_active_opposite (context : Context)
    (first second firstComponent secondComponent : JuralRelation) (state : LegalState)
    (result : queryAll context = .ok state)
    (firstScope : validateRelationScope context first = .ok ())
    (secondScope : validateRelationScope context second = .ok ())
    (firstAtomic : relationComponents first = [firstComponent])
    (secondAtomic : relationComponents second = [secondComponent])
    (certificate : conflictFree (conflictGroups (sources context)) state = true)
    (opposition : [firstComponent, secondComponent] ∈ conflictGroups (sources context))
    (established : query context second = .ok .t) :
    query context first ≠ .ok .t := by
  intro opposite
  exact certified_query_opposites_exclusive context first second firstComponent secondComponent
    state result firstScope secondScope firstAtomic secondAtomic certificate opposition ⟨opposite, established⟩

end HMC
