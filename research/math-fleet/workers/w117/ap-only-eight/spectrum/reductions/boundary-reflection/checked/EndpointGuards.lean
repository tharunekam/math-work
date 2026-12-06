import EndpointReflectionIff

namespace W117EndpointReflection

open Green17Bridge

def mirrorGuard (guard : Clause) : Clause :=
  guard.map fun p => (278 - p.1, p.2)

theorem mirrorGuard_iff (f : Nat → Bool) (guard : Clause) :
    SignedGuard (reversed f) guard ↔ SignedGuard (extended f) (mirrorGuard guard) := by
  constructor
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact h q hq
  · intro h q hq
    exact h _ (List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem transport_signed_exclusion (guard : Clause)
    (excluded : ∀ f, counterexampleCNF.eval f = true → ¬ SignedGuard f guard)
    (f : Nat → Bool) (model : counterexampleCNF.eval f = true)
    (blueSecond : f 1 = false) (blueThird : f 2 = false) (left : EssentialLeftPairs f) :
    ¬ SignedGuard (extended f) (mirrorGuard guard) := by
  intro mirrored
  exact excluded (reversed f) ((reversed_model_iff_essential f model).mpr ⟨blueSecond, blueThird, left⟩)
    ((mirrorGuard_iff f guard).mpr mirrored)

def withoutFirst (guard : Clause) : Clause :=
  guard.filter fun p => p.1 != 0

theorem normalized_guard_exact (f : Nat → Bool) (guard : Clause)
    (domain : ∀ p ∈ guard, p.1 < 278) :
    SignedGuard (reversed (reversed f)) guard ↔
      SignedGuard f (withoutFirst guard) ∧ (0, false) ∉ guard := by
  constructor
  · intro normalized
    constructor
    · intro p hp
      have parts := List.mem_filter.mp hp
      have nonzero : p.1 ≠ 0 := by simpa using parts.2
      have val := normalized p parts.1
      rw [double_reversed f p.1 (domain p parts.1), if_neg nonzero] at val
      exact val
    · intro blue
      have impossible := normalized (0, false) blue
      change reversed (reversed f) 0 = false at impossible
      simp [double_reversed f 0 (by decide)] at impossible
  · rintro ⟨interior, first⟩ p hp
    rcases p with ⟨i,b⟩
    change reversed (reversed f) i = b
    rw [double_reversed f i (domain (i,b) hp)]
    by_cases zero : i=0
    · subst i
      cases b with
      | false => exact False.elim (first hp)
      | true => rfl
    · rw [if_neg zero]
      apply interior (i,b)
      exact List.mem_filter.mpr ⟨hp, by simpa using zero⟩

end W117EndpointReflection

#print axioms W117EndpointReflection.mirrorGuard_iff
#print axioms W117EndpointReflection.transport_signed_exclusion
#print axioms W117EndpointReflection.normalized_guard_exact
