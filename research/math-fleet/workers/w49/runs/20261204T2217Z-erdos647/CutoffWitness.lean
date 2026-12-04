import MiddleFactor
import WheelCover

/-! A sufficient test for the full predecessor inequality uses all divisors
up to a common cutoff. The endpoint 24 attains this test. -/

namespace W49.CutoffWitness

open W49.FrontierWheelMath (Good not_good_iff_exists_shift)

/-- If every small positive integer divides the endpoint and each predecessor
is too small to have two factors above the cutoff, the full inequality holds. -/
theorem good_of_common_divisor_cutoff {n D : ℕ}
    (multiple : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n)
    (size : n ≤ (D+1)^2) : Good n := by
  by_contra failed
  obtain ⟨k, hk, hkn, hfail⟩ := (not_good_iff_exists_shift n).mp failed
  rw [ArithmeticFunction.sigma_zero_apply] at hfail
  have hlt : k < n := by
    by_contra! he
    have eq : n = k := by omega
    simp [eq] at hfail
  obtain ⟨a, b, ha, hb, fac⟩ :=
    W49.MiddleFactor.factorization_of_failure_of_all_small_dvd multiple hk hlt hfail
  have hprod : (D+1)^2 ≤ a*b := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

/-- All shifts at the threshold 24 satisfy the exact Erdős 647 inequality. -/
theorem good_twenty_four : Good 24 := by
  apply good_of_common_divisor_cutoff (D := 4)
  · intro d hd hD
    interval_cases d <;> decide
  · decide

#print axioms W49.CutoffWitness.good_of_common_divisor_cutoff
#print axioms W49.CutoffWitness.good_twenty_four

end W49.CutoffWitness
