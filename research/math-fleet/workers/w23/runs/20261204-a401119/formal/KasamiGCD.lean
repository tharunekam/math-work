import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.KasamiAlgebra
import Mathlib

/-!
Coprimality of the Kasami exponents in the n=2 mod 4 branch of the
registered @max-otc problem oeis-a401119. No differential-uniformity
upper bound is asserted here.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem even_plus_exponent_coprime {n k : ℕ} (hn : 0 < n) (hne : Even n)
    (hke : Even k) (hodd : Odd (n / 2)) : Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  have hnrepr : 2 * (n / 2) = n := Nat.mul_div_cancel' (even_iff_two_dvd.mp hne)
  have hkrepr : 2 * (k / 2) = k := Nat.mul_div_cancel' (even_iff_two_dvd.mp hke)
  have hexp : k * (n / 2) = n * (k / 2) := by
    calc
      k * (n / 2) = (2 * (k / 2)) * (n / 2) := by rw [hkrepr]
      _ = (2 * (n / 2)) * (k / 2) := by ring
      _ = n * (k / 2) := by rw [hnrepr]
  have hpow : Nat.ModEq (2 ^ n - 1) ((2 ^ k) ^ (n / 2)) 1 := by
    rw [← pow_mul, hexp, pow_mul]
    simpa only [one_pow] using (power_period n).pow (k / 2)
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcplus hcmod
  have hodddiv : 2 ^ k + 1 ∣ (2 ^ k) ^ (n / 2) + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ k) 1
  have hminus : c ∣ (2 ^ k) ^ (n / 2) - 1 := hcmod.trans hpow.symm.dvd'
  have htwo := Nat.dvd_sub (hcplus.trans hodddiv) hminus
  have hp : 0 < (2 ^ k) ^ (n / 2) := pow_pos (pow_pos (by decide : 0 < 2) k) _
  rw [show (2 ^ k) ^ (n / 2) + 1 - ((2 ^ k) ^ (n / 2) - 1) = 2 by omega] at htwo
  have hone := Nat.dvd_gcd htwo hcmod
  rw [(two_coprime_mersenne hn).gcd_eq_one] at hone
  exact Nat.dvd_one.mp hone

theorem kasami_cube_factor (k : ℕ) :
    (2 ^ k + 1) * kasamiExponent k = (2 ^ k) ^ 3 + 1 := by
  have ha := kasami_exponent_add k
  rw [show 2 * k = k + k by omega, pow_add] at ha
  have hb : (2 ^ k + 1) * (kasamiExponent k + 2 ^ k) =
      (2 ^ k + 1) * (2 ^ k * 2 ^ k + 1) := congrArg (fun z => (2 ^ k + 1) * z) ha
  nlinarith

theorem kasami_exponent_gcd_of_even {n k : ℕ} (hn : 0 < n) (hne : Even n)
    (hke : Even k) (hodd : Odd (n / 2)) : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1 := by
  have h3ke : Even (3 * k) :=
    even_iff_two_dvd.mpr (dvd_mul_of_dvd_right (even_iff_two_dvd.mp hke) 3)
  have hunit := even_plus_exponent_coprime hn hne h3ke hodd
  have hdiv : kasamiExponent k ∣ 2 ^ (3 * k) + 1 := by
    rw [show 3 * k = k * 3 by omega, pow_mul, ← kasami_cube_factor]
    exact dvd_mul_left _ _
  apply Nat.gcd_eq_one_iff.mpr
  intro c hc hcm
  exact Nat.gcd_eq_one_iff.mp hunit c (hc.trans hdiv) hcm

theorem kasami_exponent_gcd {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) : Nat.gcd (kasamiExponent k) (2 ^ n - 1) = 1 := by
  have hne : 2 ∣ n := hg ▸ Nat.gcd_dvd_left n k
  have hke : 2 ∣ k := hg ▸ Nat.gcd_dvd_right n k
  exact kasami_exponent_gcd_of_even (by omega) (even_iff_two_dvd.mpr hne)
    (even_iff_two_dvd.mpr hke) hodd

theorem kasami_reduced_exponent_domain {n k : ℕ} (hn : 2 ≤ n) (hg : Nat.gcd n k = 2)
    (hodd : Odd (n / 2)) :
    kasamiExponent k % (2 ^ n - 1) ∈ Finset.Icc 1 (2 ^ n - 2) ∧
      Nat.gcd (kasamiExponent k % (2 ^ n - 1)) (2 ^ n - 1) = 1 := by
  have hm : kasamiExponent k % (2 ^ n - 1) ∈ orbit n (kasamiExponent k) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul]
  have hcop := kasami_exponent_gcd hn hg hodd
  exact ⟨orbit_member_Icc hn hcop hm, orbit_member_coprime (by omega) hcop hm⟩

end MathFleet.W23.A401119
