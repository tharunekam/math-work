import ErdosHalfExponentDensity
import DensityFreshPrimes

/-! Obtain the full fresh binary divisor directly from the authenticated divisor-density proof. -/
namespace BinaryCofactor53
open BinaryCofactorDensity

theorem fresh_binary_divisor (M B : ℕ) (hM : 0 < M) :
    ∃ d : ℕ, B < d ∧ Odd d ∧ Nat.Coprime d M ∧
      ∀ n m : ℕ, Erdos1052.IsUnitaryPerfect n →
        (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) →
        padicValNat 2 n = 2*m → Odd m → ¬d ∣ m := by
  obtain ⟨p, above, _prime, cop, hp, avoids⟩ := fresh_prime_obstruction M B hM
  have residue : p % 8 = 3 ∨ p % 8 = 7 := hp
  refine ⟨p, above, Nat.odd_iff.mpr (by omega), cop, ?_⟩
  intro n m hu unique equal odd
  have oddMod : m%2 = 1 := Nat.odd_iff.mp odd
  have four : padicValNat 2 n % 4 = 2 := by omega
  have half : padicValNat 2 n / 2 = m := by omega
  exact avoids m (half ▸ allowed_half_exponent hu unique four)

end BinaryCofactor53
