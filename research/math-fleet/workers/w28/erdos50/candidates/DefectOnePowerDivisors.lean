import Mathlib

namespace MathFleet.W28

/-- The exponent in `V ^ d = M + 1` divides `φ(M)`: a positive remainder
    would give a positive multiple of `M` strictly below `M`. -/
private theorem exponent_dvd_totient_of_pow_succ {V d M : ℕ}
    (hV : 1 < V) (hd : 0 < d) (hpow : V ^ d = M + 1) :
    d ∣ M.totient := by
  have hcop : Nat.Coprime V M := by
    apply (Nat.coprime_pow_left_iff hd V M).mp
    simp [hpow, Nat.coprime_self_add_left]
  have hcycle : V ^ d ≡ 1 [MOD M] := by
    rw [hpow]
    apply Nat.ModEq.symm
    exact (Nat.modEq_iff_dvd' (show 1 ≤ M + 1 by omega)).mpr (by simp)
  have hrem : V ^ (M.totient % d) ≡ 1 [MOD M] := calc
    V ^ (M.totient % d) ≡ (V ^ d) ^ (M.totient / d) * V ^ (M.totient % d) [MOD M] := by
      simpa only [one_pow, one_mul] using
        ((hcycle.pow (M.totient / d)).symm.mul_right (V ^ (M.totient % d)))
    _ = V ^ M.totient := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    _ ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
  apply Nat.dvd_iff_mod_eq_zero.mpr
  by_contra hne
  have hlo := Nat.one_lt_pow hne hV
  have hhi := Nat.pow_lt_pow_right hV (Nat.mod_lt M.totient hd)
  have hle := Nat.le_of_dvd (show 0 < V ^ (M.totient % d) - 1 by omega) hrem.symm.dvd'
  omega

/-- For defect one, the complete-power exponent divides twice the totient. -/
theorem complete_power_exponent_dvd_twice_totient (m V d : ℕ)
    (hV : 2 ≤ V) (hd : 2 ≤ d)
    (hphi : 4 * Nat.totient m = 3 * m + 1) (hpow : 3 * m + 1 = V ^ d) :
    d ∣ 2 * Nat.totient m := by
  have hthree : ¬ 3 ∣ m := by
    rintro ⟨w, rfl⟩
    by_cases hw : 3 ∣ w
    · rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 3) hw] at hphi
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) hw] at hphi
      have hwle := Nat.totient_le w
      omega
  have h := exponent_dvd_totient_of_pow_succ (M := 3 * m) hV (by omega : 0 < d) hpow.symm
  rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 3) hthree] at h
  exact h

/-- Every prime factor of the exponent of a complete power at totient defect
    one divides its base, including the primes two and three. -/
theorem prime_dvd_complete_power_exponent (m V d : ℕ)
    (hV : 2 ≤ V) (hd : 2 ≤ d)
    (hphi : 4 * Nat.totient m = 3 * m + 1) (hpow : 3 * m + 1 = V ^ d) :
    ∀ q : ℕ, q.Prime → q ∣ d → q ∣ V := by
  intro q hq hqd
  apply hq.dvd_of_dvd_pow (n := d)
  have h := complete_power_exponent_dvd_twice_totient m V d hV hd hphi hpow
  refine hqd.trans (h.trans ?_)
  rw [← hpow, ← hphi]
  exact ⟨2, by ring⟩

end MathFleet.W28
