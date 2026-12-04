import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwelveProjection
import Mathlib

/-! All dimensions divisible by twelve inherit this explicit list of possible
unit residues. The count is a necessary restriction, not a sufficiency claim
in extensions. Original problem: oeis-a401119, @max-otc. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def twelveAllowedResidues : Finset ℕ :=
  ([73, 146, 292, 521, 577, 584, 731, 1042, 1154, 1168, 1462, 1627, 1739, 1753, 2047, 2084, 2308, 2336, 2413, 2861, 2917, 2924, 3071, 3254, 3478, 3506, 3583, 3839, 3967, 4031, 4063, 4079, 4087, 4091, 4093, 4094] : List ℕ).toFinset

theorem twelve_allowed_residues_as_orbits :
    twelveAllowedResidues = (orbit 12 73 ∪ orbit 12 731) ∪ orbit 12 2047 := by
  decide +kernel

theorem twelve_allowed_residue_card : twelveAllowedResidues.card = 36 := by decide +kernel

theorem twelve_allowed_are_units :
    twelveAllowedResidues.filter (fun r => Nat.Coprime r 4095) = twelveAllowedResidues := by
  decide +kernel

theorem twelve_modulus_totient : Nat.totient 4095 = 1728 := by
  calc
    Nat.totient 4095 =
        ((Nat.totient 9 * Nat.totient 5) * Nat.totient 7) * Nat.totient 13 := by
      rw [show 4095 = 315 * 13 by decide, Nat.totient_mul (by decide : Nat.Coprime 315 13),
        show 315 = 45 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 45 7),
        show 45 = 9 * 5 by decide, Nat.totient_mul (by decide : Nat.Coprime 9 5)]
    _ = 1728 := by decide +kernel

theorem twelve_allowed_one_in_forty_eight :
    Nat.totient 4095 = 48 * twelveAllowedResidues.card := by
  rw [twelve_modulus_totient, twelve_allowed_residue_card]

theorem admissible_mod4095_mem_explicit {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun i => Nat.gcd i (2^n-1)=1 ∧ diffUnif n i=4)) :
    d % 4095 ∈ twelveAllowedResidues := by
  have ho := admissible_reduction_at_twelve hn h12 hd
  have hself : d % 4095 ∈ orbit 12 (d % 4095) := by
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by decide), ?_⟩
    change (2 ^ (0 : ℕ) * (d % 4095)) % 4095 = d % 4095
    simp
  rw [twelve_allowed_residues_as_orbits]
  simp only [twelvePositiveOrbits, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with h | h | h
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hself)))
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hself)))
  · rw [h] at hself
    exact Finset.mem_union.mpr (Or.inr hself)

theorem diffUnif_gt_four_of_forbidden_mod4095 {n d : ℕ} (hn : 0 < n) (h12 : 12 ∣ n)
    (hr : d ∈ Finset.Icc 1 (2 ^ n - 2)) (hc : Nat.gcd d (2 ^ n - 1) = 1)
    (hbad : d % 4095 ∉ twelveAllowedResidues) : 4 < diffUnif n d := by
  have he : Even n := even_iff_two_dvd.mpr ((by decide : 2 ∣ 12).trans h12)
  have hpos := (Finset.mem_Icc.mp hr).1
  have hlo := four_le_diffUnif_of_coprime_even hn he (by omega) hc
  by_contra h
  have heq := Nat.le_antisymm (Nat.le_of_not_gt h) hlo
  exact hbad (admissible_mod4095_mem_explicit hn h12 (Finset.mem_filter.mpr ⟨hr, hc, heq⟩))

end MathFleet.W23.A401119
