import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Bracken
import FleetResearch.W23.A401119.Subfield
import FleetResearch.W23.A401119.Inverse
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem bl_residue_period (k : ℕ) :
    blExponent (k + 4) % 15 = blExponent k % 15 := by
  unfold blExponent
  rw [show 2 * (k + 4) = 2 * k + 8 by omega, pow_add, pow_add (2 : ℕ) k 4]
  norm_num <;> omega

theorem bl_residue_odd (k : ℕ) (hk : Odd k) :
    blExponent k % 15 = 7 ∨ blExponent k % 15 = 13 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k < 4
    · interval_cases k <;> norm_num [blExponent, Nat.odd_iff] at *
    · have heq : k - 4 + 4 = k := by omega
      have hpar := Nat.odd_iff.mp hk
      have ho : Odd (k - 4) := Nat.odd_iff.mpr (by omega)
      have hp := bl_residue_period (k - 4)
      rw [heq] at hp
      rw [hp]
      exact ih (k - 4) (by omega) ho

theorem diffUnif_four_seven : diffUnif 4 7 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 3 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_four_thirteen : diffUnif 4 13 = 4 := by
  have hi : diffUnif 4 14 = 4 := diffUnif_inverse (n := 4) (by decide) (by decide)
  exact (diffUnif_shift_mod 4 14 1 (by decide) (by decide) (by decide)).trans hi

theorem diffUnif_bl_eq_four {k : ℕ} (hk : 0 < k) (ho : Odd k) :
    diffUnif (4 * k) (blExponent k) = 4 := by
  have hd : blExponent k ≠ 0 := by unfold blExponent; omega
  have hr : blExponent k % (2 ^ 4 - 1) ≠ 0 := by
    change blExponent k % 15 ≠ 0
    rcases bl_residue_odd k ho with h | h <;> omega
  have h := diffUnif_subfield_mod_le (t := 4) (n := 4 * k)
    (by decide) (by omega) (dvd_mul_right 4 k) (blExponent k) hd hr
  change diffUnif 4 (blExponent k % 15) ≤ diffUnif (4 * k) (blExponent k) at h
  apply le_antisymm (diffUnif_bl_le_four hk)
  rcases bl_residue_odd k ho with hres | hres
  · rwa [hres, diffUnif_four_seven] at h
  · rwa [hres, diffUnif_four_thirteen] at h

end MathFleet.W23.A401119
