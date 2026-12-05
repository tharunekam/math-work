/- The cutoff-14 state, written for an arbitrary membership predicate so its
   support bookkeeping can be checked independently of the search library. -/
namespace MathFleet.W99

theorem state_for_thirteen (P : Nat → Prop) (h5 : P 5) (h7 : P 7) (h13 : P 13)
    (h3 : ¬ P 3) (hsmall : ∀ p, P p → p < 14 → p = 13 ∨ p = 5 ∨ p = 7) :
    (∀ x ∈ ([13, 7, 5, 23, 137, 547] : List Nat), x = 23 ∨ x = 137 ∨ x = 547 ∨ P x) ∧
    ([13, 7, 5, 23, 137, 547] : List Nat).Nodup ∧
    (∀ y ∈ ([3] : List Nat), ¬ (y = 23 ∨ y = 137 ∨ y = 547 ∨ P y)) ∧
    ∀ p : Nat, (p = 23 ∨ p = 137 ∨ p = 547 ∨ P p) → p < 14 →
      p ∈ ([13, 7, 5, 23, 137, 547] : List Nat) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h5, h7, h13]
  · intro y hy
    have hy3 : y = 3 := by simpa using hy
    subst y
    simp [h3]
  · intro p hp hcut
    rcases hp with rfl | rfl | rfl | hp
    · omega
    · omega
    · omega
    · rcases hsmall p hp hcut with rfl | rfl | rfl <;> decide

end MathFleet.W99

#print axioms MathFleet.W99.state_for_thirteen
