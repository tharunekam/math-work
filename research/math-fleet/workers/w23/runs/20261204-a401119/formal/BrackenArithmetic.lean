import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Bracken
import Mathlib

namespace MathFleet.W23.A401119

theorem two_pow_odd_mod_three (k : ℕ) (hk : Odd k) : 2 ^ k % 3 = 2 := by
  obtain ⟨j, rfl⟩ := hk
  have h4 : Nat.ModEq 3 4 1 := by decide
  have hpow := h4.pow j
  have htwo : Nat.ModEq 3 (4 ^ j * 2) (1 ^ j * 2) := hpow.mul_right 2
  simpa only [pow_succ, pow_mul, Nat.reducePow, one_pow, one_mul, Nat.ModEq,
    Nat.reduceMod] using htwo

theorem bl_exponent_gcd {k : ℕ} (hk : Odd k) :
    Nat.gcd (blExponent k) (2 ^ (4 * k) - 1) = 1 := by
  let q := 2 ^ k
  have hq : 0 < q := pow_pos (by decide : 0 < 2) k
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcD hcM
  have hfactor : (q - 1) * (q ^ 2 + q + 1) = q ^ 3 - 1 := by
    have hq1 : q - 1 + 1 = q := by omega
    have h3p : 0 < q ^ 3 := pow_pos hq 3
    have h3 : q ^ 3 - 1 + 1 = q ^ 3 := by omega
    nlinarith
  have hc3 : c ∣ q ^ 3 - 1 := by
    rw [← hfactor]
    exact dvd_mul_of_dvd_right (hd ▸ hcD) _
  have hcQ : c ∣ q - 1 := by
    have hh := Nat.dvd_gcd hcM hc3
    change c ∣ Nat.gcd (2 ^ (4 * k) - 1) ((2 ^ k) ^ 3 - 1) at hh
    rw [← pow_mul, Nat.pow_sub_one_gcd_pow_sub_one] at hh
    rw [Nat.mul_comm 4 k, Nat.gcd_mul_left] at hh
    norm_num at hh
    exact hh
  have hprod : (q - 1) * (q + 2) + 3 = q ^ 2 + q + 1 := by
    have hq1 : q - 1 + 1 = q := by omega
    nlinarith
  have hdiff : (q ^ 2 + q + 1) - (q - 1) * (q + 2) = 3 := by omega
  have hcThree : c ∣ 3 := by
    rw [← hdiff]
    exact Nat.dvd_sub (hd ▸ hcD) (dvd_mul_of_dvd_left hcQ _)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hcThree with h | h
  · exact h
  · subst c
    have hmod : q % 3 = 2 := two_pow_odd_mod_three k hk
    have hzero := Nat.mod_eq_zero_of_dvd hcQ
    omega

theorem bl_exponent_mem_Icc {k : ℕ} (hk : 0 < k) :
    blExponent k ∈ Finset.Icc 1 (2 ^ (4 * k) - 2) := by
  let q := 2 ^ k
  have hq : 2 ≤ q := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have hd : blExponent k = q ^ 2 + q + 1 := by
    unfold blExponent
    rw [Nat.mul_comm 2 k, pow_mul]
  have h4 : 2 ^ (4 * k) = q ^ 4 := by
    rw [Nat.mul_comm 4 k, pow_mul]
  have hp : q ^ 2 + q + 3 ≤ q ^ 4 := by
    nlinarith [Nat.mul_le_mul_left (q ^ 2) hq,
      Nat.mul_le_mul_left (q ^ 3) hq, Nat.mul_le_mul_left q hq]
  rw [hd, h4]
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

end MathFleet.W23.A401119
