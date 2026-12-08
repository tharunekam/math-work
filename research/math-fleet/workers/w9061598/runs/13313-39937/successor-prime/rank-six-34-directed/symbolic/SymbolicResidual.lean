import Mathlib

namespace E1052.SymbolicResidual

/-- If the symbolic low prime divides the simple residual's successor, a known integer absorbs it. -/
theorem dvd_multiplier_residual {j r q a C s : ℕ}
    (hjr : j*r = q+1) (hC : C = r^a*s) (hq : q ∣ s+1) :
    q ∣ j^a*C+1 := by
  have hzero : Nat.ModEq q q 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)
  have hone : Nat.ModEq q (j*r) 1 := by
    rw [hjr]
    simpa using Nat.ModEq.add_right 1 hzero
  have hpow : Nat.ModEq q ((j*r)^a*s+1) (s+1) := by
    simpa using Nat.ModEq.add_right 1 (Nat.ModEq.mul_right s (Nat.ModEq.pow a hone))
  apply Nat.modEq_zero_iff_dvd.mp
  rw [hC, ← Nat.mul_assoc, ← mul_pow]
  exact hpow.trans (Nat.modEq_zero_iff_dvd.mpr hq)

/-- A finite product of fixed factors accommodates whichever multiplier-exponent pair actually occurs. -/
theorem successor_dvd_containing_exponent {j r q a C s k E : ℕ} {S : Finset ℕ}
    (hjr : j*r = q+1) (hC : C = r^a*s) (hkq : s+1 = k*q)
    (hk : k ∣ E) (hS : j^a ∈ S) :
    s+1 ∣ E * S.prod (fun u => u*C+1) := by
  have hq : q ∣ s+1 := ⟨k, by simpa [Nat.mul_comm] using hkq⟩
  have hfactor : j^a*C+1 ∣ S.prod (fun u => u*C+1) :=
    Finset.dvd_prod_of_mem (fun u : ℕ => u*C+1) hS
  rw [hkq]
  exact mul_dvd_mul hk (dvd_trans (dvd_multiplier_residual hjr hC hq) hfactor)

/-- A quadratic multiplicative character on a residual with an odd repeated-divisor exponent. -/
theorem quadratic_character_transfer {G : Type*} [Monoid G] (χ : ℕ →* G)
    {C r s a k : ℕ} (hC : C = r^a*s) (ha : a = 2*k+1)
    (hr : χ r ^ 2 = 1) (hs : χ s = 1) : χ C = χ r := by
  rw [hC, map_mul, map_pow, hs, mul_one, ha, pow_add, pow_one, pow_mul, hr, one_pow, one_mul]

/-- A modular tip collision identifies the candidate itself when the known word modulus exceeds it. -/
theorem unique_bounded_word {m x inverse q word : ℕ}
    (hinv : Nat.ModEq m (inverse*x) 1) (hword : Nat.ModEq m (x*q) word)
    (hq : q < m) : q = (inverse*word)%m := by
  have h : Nat.ModEq m q (inverse*word) := calc
    q ≡ (inverse*x)*q [MOD m] := by simpa using (Nat.ModEq.mul_right q hinv).symm
    _ ≡ inverse*word [MOD m] := by
      simpa [Nat.mul_assoc] using Nat.ModEq.mul_left inverse hword
  exact (Nat.mod_eq_of_lt hq).symm.trans h

end E1052.SymbolicResidual
