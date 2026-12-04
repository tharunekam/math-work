import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Gold
import FleetResearch.W23.A401119.GoldCount
import Mathlib

/-!
Separating the entire Gold family from the single inverse orbit of the
registered @max-otc problem, oeis-a401119. This gives a lower bound only.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open Classical

theorem gold_small_exponent_lt_inverse {n k : ℕ} (hn : 6 ≤ n) (hk : k ≤ n / 2) :
    2 ^ k + 1 < 2 ^ (n - 1) - 1 := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : k + 2 ≤ n - 1)
  rw [pow_add] at hpow
  change 2 ^ k * 4 ≤ 2 ^ (n - 1) at hpow
  have hp : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  omega

theorem gold_orbit_ne_inverse {n k : ℕ} (hn : 6 ≤ n) (hkpos : 0 < k) (hkn : k < n) :
    orbit n (2 ^ k + 1) ≠ orbit n (2 ^ n - 2) := by
  intro heq
  have hthree : 3 ≤ n := by omega
  have hsmall (j : ℕ) (hj : j ≤ n / 2)
      (he : orbit n (2 ^ j + 1) = orbit n (2 ^ n - 2)) : False := by
    have hjn : j < n := by omega
    have hjbound := (Finset.mem_Icc.mp (gold_exponent_mem_Icc hthree hjn)).2
    have hq : 8 ≤ 2 ^ n := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hthree)
    have hself : 2 ^ j + 1 ∈ orbit n (2 ^ j + 1) := by
      apply Finset.mem_image.mpr
      refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [pow_zero, one_mul,
        Nat.mod_eq_of_lt (by omega : 2 ^ j + 1 < 2 ^ n - 1)]
    rw [he] at hself
    exact (Nat.not_le_of_lt (gold_small_exponent_lt_inverse hn hj))
      (inverse_orbit_member_lower (by omega : 2 ≤ n) hself)
  by_cases hsmallk : k ≤ n / 2
  · exact hsmall k hsmallk heq
  · have hs : orbit n (2 ^ k + 1) = orbit n (2 ^ (n - k) + 1) :=
      (gold_orbit_eq_iff hthree hkpos hkn (by omega) (by omega)).mpr (Or.inr rfl)
    exact hsmall (n - k) (by omega) (hs.symm.trans heq)

theorem inverse_orbit_not_mem_gold_family {n : ℕ} (hn : 6 ≤ n) :
    orbit n (2 ^ n - 2) ∉ goldOrbitFamily n := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, hk, he⟩
  exact gold_orbit_ne_inverse hn (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1 he

theorem gold_family_subset_admissible {n : ℕ} (hn : 3 ≤ n) (hodd : Odd (n / 2)) :
    goldOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  exact gold_orbit_mem hn hkn hg hodd

theorem gold_family_plus_inverse_le_a {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hodd : Odd (n / 2)) : Nat.totient (n / 2) / 2 + 1 ≤ a n := by
  let s := ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)
  have htwo : 2 ≤ n := by omega
  have hinv : orbit n (2 ^ n - 2) ∈ s := by
    apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) htwo)
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub : insert (orbit n (2 ^ n - 2)) (goldOrbitFamily n) ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨hinv, gold_family_subset_admissible (by omega) hodd⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (inverse_orbit_not_mem_gold_family hn),
    gold_orbit_family_card hn heven] at hc
  exact hc

theorem gold_family_lower_bound_of_mod_four {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2) :
    Nat.totient (n / 2) / 2 + 1 ≤ a n := by
  apply gold_family_plus_inverse_le_a hn
  · exact Nat.even_iff.mpr (by omega)
  · rw [Nat.odd_iff]
    omega

end MathFleet.W23.A401119
