import DirectReturnBounds
import DirectReturnPrimeEndpoints
import Mathlib.Order.Bounds.Defs

/-! The first prime in each of the two direct-return progressions. -/

namespace DirectReturnLeast

private theorem lower_of_prime {bound q : ℕ} (hq : q.Prime)
    (h : bound ≤ q ∨ ∃ d, 1 < d ∧ d < q ∧ d ∣ q) : bound ≤ q := by
  rcases h with h | ⟨d, hd, hdq, hdiv⟩
  · exact h
  · exact False.elim ((Nat.ne_of_lt hdq) ((Nat.dvd_prime_two_le hq hd).mp hdiv))

/-- The least prime in the level-18 direct-return progression. -/
theorem level18 :
    IsLeast {q : ℕ | q.Prime ∧ q % (3 * 2 ^ (18 + 2)) = 1 ∧ 53 ^ 2 ∣ q + 1}
      210817253377 := by
  refine ⟨⟨DirectReturnPrimeEndpoints.prime18, DirectReturnBounds.endpoint18⟩, ?_⟩
  intro q hq
  exact lower_of_prime hq.1 (DirectReturnBounds.level18 q hq.2.1 hq.2.2)

/-- The least prime in the level-24 direct-return progression. -/
theorem level24 :
    IsLeast {q : ℕ | q.Prime ∧ q % (3 * 2 ^ (24 + 2)) = 1 ∧ 53 ^ 2 ∣ q + 1}
      3453757685761 := by
  refine ⟨⟨DirectReturnPrimeEndpoints.prime24, DirectReturnBounds.endpoint24⟩, ?_⟩
  intro q hq
  exact lower_of_prime hq.1 (DirectReturnBounds.level24 q hq.2.1 hq.2.2)

end DirectReturnLeast
