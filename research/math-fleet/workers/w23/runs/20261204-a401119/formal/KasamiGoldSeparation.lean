import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.KasamiGoldDigits
import FleetResearch.W23.A401119.KasamiOrbit
import FleetResearch.W23.A401119.KasamiGCD
import FleetResearch.W23.A401119.InverseGoldCount
import Mathlib

/- Disjointness of the two crossed Gold / inverse Kasami pairings for the
registered @max-otc target. The arithmetic lemma concerns the entire
canonical orbit, so the unreduced Kasami exponent need not be below 2^n-1. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem kasami_gold_product_not_power {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (t : ℕ) :
    ¬ Nat.ModEq (2 ^ n - 1) (kasamiExponent k * (2 ^ l + 1)) (2 ^ t) := by
  obtain ⟨hkn, hkg⟩ := mem_goldIndices.mp hk
  obtain ⟨hln, hlg⟩ := mem_goldIndices.mp hl
  have hn2 : 2 ∣ n := hkg ▸ Nat.gcd_dvd_left n k
  have hk2 : 2 ∣ k := hkg ▸ Nat.gcd_dvd_right n k
  have hl2 : 2 ∣ l := hlg ▸ Nat.gcd_dvd_right n l
  have hnr : 2 * (n / 2) = n := Nat.mul_div_cancel' hn2
  have hkr : 2 * (k / 2) = k := Nat.mul_div_cancel' hk2
  have hlr : 2 * (l / 2) = l := Nat.mul_div_cancel' hl2
  have hkp := gold_index_pos (by omega : 3 ≤ n) hk
  have hlp := gold_index_pos (by omega : 3 ≤ n) hl
  have hc : Nat.Coprime (k / 2) (n / 2) := by
    have hg := Nat.coprime_div_gcd_div_gcd (m := n) (n := k) (by rw [hkg]; decide)
    simpa only [hkg] using hg.symm
  have hf (i : ℕ) : (2 : ℕ) ^ (2 * i) = 4 ^ i := by norm_num [pow_mul]
  have hpn : (2 : ℕ) ^ n = 4 ^ (n / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hnr.symm).trans (hf _)
  have hpk : (2 : ℕ) ^ k = 4 ^ (k / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hkr.symm).trans (hf _)
  have hpl : (2 : ℕ) ^ l = 4 ^ (l / 2) :=
    (congrArg (fun i : ℕ => 2 ^ i) hlr.symm).trans (hf _)
  have hp2 : (2 : ℕ) ^ (2 * k) = 4 ^ (2 * (k / 2)) :=
    (hf k).trans (congrArg (fun i : ℕ => 4 ^ i) hkr.symm)
  unfold kasamiExponent
  rw [hpn, hpl, hpk, hp2]
  exact kasami_gold_product_not_four_power (by omega) (by omega) (by omega) hc
    (by omega) (by omega) t

theorem product_modEq_power_of_orbit_eq_inverse {n d e : ℕ} (hn : 0 < n)
    (he : Nat.gcd e (2 ^ n - 1) = 1) (h : orbit n d = orbit n (mersenneInverse n e)) :
    ∃ t : ℕ, Nat.ModEq (2 ^ n - 1) (d * e) (2 ^ t) := by
  have hself : d % (2 ^ n - 1) ∈ orbit n d := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr hn, ?_⟩
    simp only [pow_zero, one_mul]
  rw [h] at hself
  rcases Finset.mem_image.mp hself with ⟨t, _ht, hshift⟩
  have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ t * mersenneInverse n e) d := hshift
  have hm := hmod.symm.mul_right e
  rw [show 2 ^ t * mersenneInverse n e * e = 2 ^ t * (e * mersenneInverse n e) by ring] at hm
  exact ⟨t, hm.trans (by simpa only [mul_one] using (mersenne_inverse_spec he).mul_left (2 ^ t))⟩

theorem kasami_gold_inverse_pair_ne {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (kasamiExponent k) ≠ orbit n (mersenneInverse n (2 ^ l + 1)) := by
  intro h
  have hlcop := gold_exponent_gcd (mem_goldIndices.mp hl).2 hodd
  rcases product_modEq_power_of_orbit_eq_inverse (by omega) hlcop h with ⟨t, ht⟩
  exact kasami_gold_product_not_power hn hk hl t ht

theorem gold_kasami_inverse_pair_ne {n k l : ℕ} (hn : 10 ≤ n)
    (hk : k ∈ goldIndices n) (hl : l ∈ goldIndices n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ l + 1) ≠ orbit n (mersenneInverse n (kasamiExponent k)) := by
  intro h
  have hkcop := kasami_exponent_gcd (by omega) (mem_goldIndices.mp hk).2 hodd
  rcases product_modEq_power_of_orbit_eq_inverse (by omega) hkcop h with ⟨t, ht⟩
  exact kasami_gold_product_not_power hn hk hl t (by simpa only [Nat.mul_comm (2 ^ l + 1)] using ht)

theorem kasami_inverse_gold_orbit_disjoint {n : ℕ} (hn : 10 ≤ n) (hodd : Odd (n / 2)) :
    Disjoint (kasamiOrbitFamily n) (inverseGoldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hkas hgold
  rcases Finset.mem_image.mp hkas with ⟨k, hk, rfl⟩
  rcases (mem_inverseGoldOrbitFamily (by omega) hodd).mp hgold with ⟨l, hl, he⟩
  exact kasami_gold_inverse_pair_ne hn hk hl hodd he.symm

end MathFleet.W23.A401119
