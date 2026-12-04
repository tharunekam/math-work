import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.GoldBound
import FleetResearch.W23.A401119.GoldInverseDisjoint
import FleetResearch.W23.A401119.InverseOrbit
import Mathlib

/-!
The inverse Gold family, its injection into admissible Frobenius orbits,
and its disjointness from the Gold family and the single inverse orbit.
This is a lower bound for the registered @max-otc problem oeis-a401119.
-/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119
open Classical

noncomputable def inverseGoldOrbitFamily (n : ℕ) : Finset (Finset ℕ) :=
  (goldOrbitFamily n).image (fun u => u.image (mersenneInverse n))

theorem gold_index_unit_bounds {n k : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2))
    (hk : k ∈ goldIndices n) :
    0 < 2 ^ k + 1 ∧ 2 ^ k + 1 < 2 ^ n - 1 ∧ Nat.gcd (2 ^ k + 1) (2 ^ n - 1) = 1 := by
  obtain ⟨hkn, hg⟩ := mem_goldIndices.mp hk
  have him := Finset.mem_Icc.mp (gold_exponent_mem_Icc (by omega : 3 ≤ n) hkn)
  have hq : 4 ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ n)
  exact ⟨by omega, by omega, gold_exponent_gcd hg hodd⟩

theorem mem_inverseGoldOrbitFamily {n : ℕ} {u : Finset ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    u ∈ inverseGoldOrbitFamily n ↔
      ∃ k ∈ goldIndices n, orbit n (mersenneInverse n (2 ^ k + 1)) = u := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact ⟨k, hk, (mersenne_inverse_image_orbit (by omega) hlt hcop).symm⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
    exact Finset.mem_image.mpr ⟨orbit n (2 ^ k + 1),
      Finset.mem_image.mpr ⟨k, hk, rfl⟩, mersenne_inverse_image_orbit (by omega) hlt hcop⟩

theorem inverse_gold_family_card {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    (inverseGoldOrbitFamily n).card = Nat.totient (n / 2) / 2 := by
  calc
    (inverseGoldOrbitFamily n).card = (goldOrbitFamily n).card := by
      apply Finset.card_image_of_injOn
      intro u hu v hv heq
      rcases Finset.mem_image.mp hu with ⟨k, hk, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨l, hl, rfl⟩
      obtain ⟨_, hklt, hkcop⟩ := gold_index_unit_bounds hn hodd hk
      obtain ⟨_, hllt, hlcop⟩ := gold_index_unit_bounds hn hodd hl
      change (orbit n (2 ^ k + 1)).image (mersenneInverse n) =
        (orbit n (2 ^ l + 1)).image (mersenneInverse n) at heq
      rw [mersenne_inverse_image_orbit (by omega) hklt hkcop,
        mersenne_inverse_image_orbit (by omega) hllt hlcop] at heq
      exact (mersenne_inverse_orbit_eq_iff (by omega) hklt hkcop hllt hlcop).mp heq
    _ = Nat.totient (n / 2) / 2 := gold_orbit_family_card hn heven

theorem gold_inverse_gold_disjoint {n : ℕ} (hn : 6 ≤ n) (heven : Even n) (hodd : Odd (n / 2)) :
    Disjoint (goldOrbitFamily n) (inverseGoldOrbitFamily n) := by
  apply Finset.disjoint_left.mpr
  intro u hgold hinv
  rcases Finset.mem_image.mp hgold with ⟨l, hl, rfl⟩
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hinv with ⟨k, hk, he⟩
  obtain ⟨_, hllt, _⟩ := gold_index_unit_bounds hn hodd hl
  obtain ⟨_, _, hkcop⟩ := gold_index_unit_bounds hn hodd hk
  have hself : 2 ^ l + 1 ∈ orbit n (2 ^ l + 1) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hllt]
  rw [← he] at hself
  obtain ⟨hkn, hkg⟩ := mem_goldIndices.mp hk
  obtain ⟨hln, hlg⟩ := mem_goldIndices.mp hl
  have hke : 2 ∣ k := hkg ▸ Nat.gcd_dvd_right n k
  have hle : 2 ∣ l := hlg ▸ Nat.gcd_dvd_right n l
  exact gold_not_mem_inverse_gold_orbit (by omega) (even_iff_two_dvd.mp heven)
    (gold_index_pos (by omega) hk) hkn hke (gold_index_pos (by omega) hl) hln hle
    (mersenne_inverse_spec hkcop) hself

theorem inverse_orbit_not_mem_inverse_gold_family {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    orbit n (2 ^ n - 2) ∉ inverseGoldOrbitFamily n := by
  intro h
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp h with ⟨k, hk, he⟩
  obtain ⟨_, hlt, hcop⟩ := gold_index_unit_bounds hn hodd hk
  have htwo : 2 ≤ n := by omega
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
  have hh := he.trans (congrArg (orbit n) (mersenne_inverse_of_inverse_exponent htwo).symm)
  have heq := (mersenne_inverse_orbit_eq_iff htwo hlt hcop (by omega)
    (inverse_exponent_gcd htwo)).mp hh
  exact gold_orbit_ne_inverse hn (gold_index_pos (by omega) hk) (mem_goldIndices.mp hk).1 heq

theorem inverse_gold_family_subset_admissible {n : ℕ} (hn : 6 ≤ n) (hodd : Odd (n / 2)) :
    inverseGoldOrbitFamily n ⊆ ((Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  intro u hu
  rcases (mem_inverseGoldOrbitFamily hn hodd).mp hu with ⟨k, hk, rfl⟩
  have htwo : 2 ≤ n := by omega
  obtain ⟨hkpos, _, hkcop⟩ := gold_index_unit_bounds hn hodd hk
  have hpos := mersenne_inverse_pos htwo hkcop
  have hlt := mersenne_inverse_lt htwo (2 ^ k + 1)
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
  have hprod := mersenne_inverse_spec hkcop
  change ((2 ^ k + 1) * mersenneInverse n (2 ^ k + 1)) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hprod
  rw [Nat.mod_eq_of_lt (mersenne_one_lt htwo)] at hprod
  have hdu := diffUnif_eq_of_mod_inverse n (2 ^ k + 1) (mersenneInverse n (2 ^ k + 1))
    (by omega) (by omega) (by omega) hprod
  have hfour := diffUnif_gold_of_gcd_two htwo (mem_goldIndices.mp hk).2
  exact Finset.mem_image.mpr ⟨mersenneInverse n (2 ^ k + 1),
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      mersenne_inverse_coprime hkcop, hdu.symm.trans hfour⟩, rfl⟩

theorem gold_and_inverse_gold_lower_bound {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hodd : Odd (n / 2)) : Nat.totient (n / 2) + 1 ≤ a n := by
  let s := ((Finset.Icc 1 (2 ^ n - 2)).filter
    (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n)
  have htwo : 2 ≤ n := by omega
  have hinv : orbit n (2 ^ n - 2) ∈ s := by
    apply Finset.mem_image.mpr
    refine ⟨2 ^ n - 2, Finset.mem_filter.mpr ⟨?_, inverse_exponent_gcd htwo,
      diffUnif_inverse htwo heven⟩, rfl⟩
    have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) htwo
    exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hsub : insert (orbit n (2 ^ n - 2)) (goldOrbitFamily n ∪ inverseGoldOrbitFamily n) ⊆ s := by
    apply Finset.insert_subset_iff.mpr
    refine ⟨hinv, ?_⟩
    intro u hu
    rcases Finset.mem_union.mp hu with hg | hi
    · exact gold_family_subset_admissible (by omega) hodd hg
    · exact inverse_gold_family_subset_admissible hn hodd hi
  have hnot : orbit n (2 ^ n - 2) ∉ goldOrbitFamily n ∪ inverseGoldOrbitFamily n := by
    intro h
    rcases Finset.mem_union.mp h with hg | hi
    · exact inverse_orbit_not_mem_gold_family hn hg
    · exact inverse_orbit_not_mem_inverse_gold_family hn hodd hi
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint
    (gold_inverse_gold_disjoint hn heven hodd), gold_orbit_family_card hn heven,
    inverse_gold_family_card hn heven hodd] at hc
  change Nat.totient (n / 2) + 1 ≤ s.card
  obtain ⟨w, hw⟩ := Nat.totient_even (by omega : 2 < n / 2)
  omega

theorem gold_and_inverse_gold_lower_bound_of_mod_four {n : ℕ} (hn : 6 ≤ n) (hmod : n % 4 = 2) :
    Nat.totient (n / 2) + 1 ≤ a n := by
  apply gold_and_inverse_gold_lower_bound hn
  · exact Nat.even_iff.mpr (by omega)
  · rw [Nat.odd_iff]
    omega

end MathFleet.W23.A401119
