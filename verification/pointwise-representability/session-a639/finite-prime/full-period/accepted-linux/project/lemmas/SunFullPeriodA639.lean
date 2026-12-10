import lemmas.SunPeelingIntegration87e9
import SunDigitArithmeticA62e
import lemmas.SunCoreSurvivorsA639
import lemmas.SunFinitePrimeResidualsA639

/-!
# The one-period finite sieve in the original square coordinates

Original sieve: sess-20261208-1450-91c7b2. Arithmetic and decoding: a62e.
Schedule, restoration and the lift interface: 87e9. Prime semantics: 062e.
Core seeds, columns and assembly: sess-20261210-0037-a639.

This is a finite prime cutoff, not a pointwise two-square theorem.
-/

namespace SunFullPeriodA639

open SunPeelingCertificateA639 (period survivorLowerBound)

/-- Discharge the two one-step laws with the original arithmetic interface
and start the actual reverse schedule at the certified core seeds. -/
theorem restored : SunFinitePrimeResidualsA639.Restored := by
  have keep : SunPeelingIntegration87e9.PreserveLift := by
    intro m N b t r hm hb
    exact SunDigitArithmeticA62e.lift_avoids_of_avoids (t := t) hm hb
  have one : SunPeelingIntegration87e9.UniqueLift := by
    intro N q d b r t u hd hdN gcd ht hu htbad hubad
    have cop : Nat.Coprime q (N / d) := gcd
    exact SunDigitArithmeticA62e.at_most_one_bad_digit
      (b := b) (r := r) hd hdN cop ht hu htbad hubad
  intro f
  exact SunPeelingIntegration87e9.numeric_survivors keep one f
    (SunCoreSurvivorsA639.coreSeeds f)
    (SunCoreSurvivorsA639.coreSeeds_nodup f)
    (SunCoreSurvivorsA639.coreSeeds_length_lower f)
    (SunCoreSurvivorsA639.coreSeeds_safe f)

private theorem weighted_square (p a b : Nat) :
    (2 ^ a * p ^ b) ^ 2 = 4 ^ a * (p ^ 2) ^ b := by
  have flip (x k : Nat) : (x ^ k) ^ 2 = (x ^ 2) ^ k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 2]
  exact (Nat.mul_pow _ _ _).trans (congrArg₂ Nat.mul (flip 2 a) (flip p b))

/-- The exact original offsets with a simultaneous lower bound on distinct
positive residuals surviving all tested inert primes. -/
theorem finite_sieve {n : Nat} (h4 : ¬ 4 ∣ n) (hsize : 8 * 9 ^ (period + 1) < n) :
    ∃ a c : Nat, a ≤ 1 ∧ c ≤ 1 ∧ ∃ rs : List Nat, rs.Nodup ∧
      (if n % 3 = 1 then 2 else 9) * survivorLowerBound ≤ rs.length ∧
      ∀ r ∈ rs, 0 < r ∧ r % 4 = 1 ∧ (¬ 3 ∣ r ∨ (9 ∣ r ∧ ¬ 27 ∣ r)) ∧
        (∀ p : Nat, p.Prime → 7 ≤ p → p ≤ 9239 → p % 4 = 3 → ¬ p ∣ r) ∧
        ∃ b d : Nat, b < period ∧ d < 9 ∧
          n = (2 ^ a * 3 ^ (b + 2)) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + r := by
  have hmod : n % 4 ≠ 0 := fun h => h4 (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨a, c, ha, hc, rs, hd, hl, hall⟩ :=
    SunFinitePrimeResidualsA639.finite_prime_residuals (n := n) restored hmod hsize
  refine ⟨a, c, ha, hc, rs, hd, hl, ?_⟩
  intro r hr
  obtain ⟨pos, hm, h3, hp, b, d, hb, hcol, he⟩ := hall r hr
  refine ⟨pos, hm, h3, hp, b, d, hb, hcol, ?_⟩
  rw [weighted_square, weighted_square, Nat.add_comm _ r, ← Nat.add_assoc]
  exact he

end SunFullPeriodA639
