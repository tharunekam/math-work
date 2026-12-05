import CanonicalMersenneEndpoints
import CanonicalAllRuns

namespace MathFleet.W104.Mersenne

open OMA.S_oeis_a401119

/-- Exact registered classification for all nonempty, nonconstant cyclic one-bit
runs, their Frobenius rotations, and their multiplicative inverses when defined. -/
theorem canonical_registered_runs_iff {n k d j : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) (hd : d ∈ Finset.Icc 1 (2 ^ n - 2)) (hj : j < n)
    (hrot : d = (2 ^ j * (2 ^ k - 1)) % (2 ^ n - 1) ∨
      (d * (2 ^ k - 1)) % (2 ^ n - 1) = 2 ^ j) :
    d ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k + 1 = n := by
  apply registered_run_cases hn he hk hkn hd hj hrot
  obtain ⟨m, rfl⟩ := he
  exact fun h3 hmax => canonical_six_all_runs h3 (by omega)

/-- Specialization to the ordinary integer with its low `k` bits equal to one. -/
theorem canonical_registered_run_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) :
    (2 ^ k - 1) ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k + 1 = n := by
  have hp : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt := MathFleet.W23.A401119.power_lt_modulus (by omega : 2 ≤ n) hkn
  apply canonical_registered_runs_iff (j := 0) hn he hk hkn
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
  left
  rw [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega)]

/-- The canonical representative of the negated run is the complementary
run rotated by `k` positions. Its only registered length is one. -/
theorem canonical_registered_negated_run_iff {n k : ℕ} (hn : 2 ≤ n) (he : Even n)
    (hk : 1 ≤ k) (hkn : k < n) :
    (2 ^ n - 2 ^ k) ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun e => Nat.gcd e (2 ^ n - 1) = 1 ∧ diffUnif n e = 4) ↔ k = 1 := by
  have hp : 2 ≤ 2 ^ k := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hlt := MathFleet.W23.A401119.power_lt_modulus hn hkn
  have hpow : 2 ^ k * 2 ^ (n-k) = 2 ^ n := by
    rw [← pow_add, show k + (n-k) = n by omega]
  have heq : 2 ^ k * (2 ^ (n-k) - 1) = 2 ^ n - 2 ^ k := by
    rw [Nat.mul_sub, mul_one, hpow]
  have hrot : 2 ^ n - 2 ^ k = 2 ^ k * (2 ^ (n-k) - 1) % (2 ^ n - 1) := by
    rw [heq, Nat.mod_eq_of_lt (by omega)]
  rw [canonical_registered_runs_iff (k := n-k) (j := k) hn he (by omega) (by omega)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hkn (Or.inl hrot)]
  omega

#print axioms canonical_registered_negated_run_iff
#print axioms canonical_registered_run_iff
#print axioms canonical_registered_runs_iff

end MathFleet.W104.Mersenne
