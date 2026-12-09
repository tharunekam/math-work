import Mathlib.Tactic

namespace A154258.FullMean

/-- If both axes are geometrically separated, a bounded translation is also recoverable. -/
theorem separated_summands_with_marks
    {A B a b p q K : Nat}
    (dominant : A ≠ B → 9*A ≤ 8*B ∨ 9*B ≤ 8*A)
    (minor : a ≠ b → 9*a ≤ 8*b ∨ 9*b ≤ 8*a)
    (smallA : 16*a < A) (smallB : 16*b < B)
    (_largeA : 16*K < A) (_largeB : 16*K < B)
    (aboveA : 8*K < a) (aboveB : 8*K < b)
    (pK : p ≤ K) (qK : q ≤ K)
    (same : A + a + p = B + b + q) : A = B ∧ a = b ∧ p = q := by
  have leaders : A = B := by
    by_contra h
    rcases dominant h with h₁ | h₂ <;> omega
  have smaller : a = b := by
    by_contra h
    rcases minor h with h₁ | h₂ <;> omega
  exact ⟨leaders, smaller, by omega⟩

#print axioms separated_summands_with_marks
end A154258.FullMean
