import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiSelfDisjoint
import FleetResearch.W23.A401119.KasamiGoldSeparation
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem kasami_exponent_base_four (a : ℕ) :
    kasamiExponent (2 * a) = 4 ^ (2 * a) - 4 ^ a + 1 := by
  unfold kasamiExponent
  rw [pow_mul (2 : ℕ) 2 (2 * a), pow_mul (2 : ℕ) 2 a]
  norm_num

theorem kasami_standard_product_not_power {n k l : ℕ} (hn : 14 ≤ n)
    (hk : Nat.gcd n k = 2) (hl : Nat.gcd n l = 2) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) (kasamiExponent k * kasamiExponent l) (2 ^ t) := by
  have hn2 : 2 ∣ n := hk ▸ Nat.gcd_dvd_left n k
  have hk2 : 2 ∣ k := hk ▸ Nat.gcd_dvd_right n k
  have hl2 : 2 ∣ l := hl ▸ Nat.gcd_dvd_right n l
  obtain ⟨m, rfl⟩ := hn2
  obtain ⟨a, rfl⟩ := hk2
  obtain ⟨b, rfl⟩ := hl2
  have hca : Nat.Coprime a m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    rw [Nat.gcd_mul_left] at hk
    omega
  have hcb : Nat.Coprime b m := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    rw [Nat.gcd_mul_left] at hl
    omega
  rw [kasami_exponent_base_four, kasami_exponent_base_four,
    show (2 : ℕ) ^ (2 * m) = 4 ^ m from pow_mul 2 2 m]
  exact kasami_product_not_two_power (by omega) hca hcb t

theorem kasami_inverse_kasami_pair_ne {n k l : ℕ} (hn : 14 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (kasamiExponent k) ≠ orbit n (mersenneInverse n (kasamiExponent l)) := by
  intro he
  have hc := kasami_exponent_gcd (by omega) (mem_goldIndices.mp hl).2 hodd
  obtain ⟨t, ht⟩ := product_modEq_power_of_orbit_eq_inverse (by omega) hc he
  exact kasami_standard_product_not_power hn (mem_goldIndices.mp hk).2 (mem_goldIndices.mp hl).2 t ht

end MathFleet.W23.A401119
