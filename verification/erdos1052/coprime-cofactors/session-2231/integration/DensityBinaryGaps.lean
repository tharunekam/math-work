import ErdosHalfExponentDensity
import DensityGaps

/-! Recover the binary gap endpoint from the verified density of realized half-exponents. -/
namespace BinaryCofactor53
open BinaryCofactorDensity

theorem arbitrary_binary_gaps (a s length B : ℕ) (hs : 0 < s)
    (h2 : 2 ∣ s) (ha : Odd a) :
    ∃ j : ℕ, B < j ∧ ∀ i < length, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
      padicValNat 2 n ≠ 2*(a+s*(j+i)) := by
  classical
  obtain ⟨j, above, gaps⟩ := density_zero_progression_gaps realizedHalf realized_half_density_zero
    a s length B hs
  refine ⟨j, above, ?_⟩
  intro i hi n hn unique equal
  have evenTerm : 2 ∣ s * (j+i) := h2.trans (dvd_mul_right s (j+i))
  have parity : (a + s * (j+i)) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd evenTerm, Nat.add_zero, Nat.odd_iff.mp ha]
  have present : realizedHalf (a+s*(j+i)) = true := by
    simpa only [realizedHalf, decide_eq_true_eq] using
      (show ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) ∧
        padicValNat 2 n = 2*(a+s*(j+i)) ∧ (a+s*(j+i))%2 = 1 from
        ⟨n, hn, unique, equal, parity⟩)
  exact Bool.noConfusion (present.symm.trans (gaps i hi))

end BinaryCofactor53
