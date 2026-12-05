import W34SupportOverlap
import W34EnergyGap

/-!
# Uniform expansion of the full signed support under nonzero integer shifts

This is a finite result about the whole support A+A-A, with no assertion
about a positive proportion of missing integers inside the original interval.
-/

namespace W34SupportExpansion

open W34Signed W34SignedSupport W34SignedCorrelation W34SupportOverlap W34Difference

theorem twice_signed_support_card {A : Finset ℕ} (hB3 : IsB3 A) :
    2 * (fullSignedImage A).card =
      A.card * (A.card * (A.card - 1)) + 2 * A.card := by
  rw [card_fullSignedImage hB3, ← mul_choose_two, ← twice_choose_two]
  ring

theorem nonzero_shift_expansion {A : Finset ℕ} (hB3 : IsB3 A) (hsize : 6 ≤ A.card)
    {t : ℤ} (ht : t ≠ 0) :
    (A.card : ℝ) ^ 3 / 20000 - 73 * (A.card : ℝ) ^ 2 / 4 + (A.card : ℝ) <
      ((fullSignedImage A \ translateSet (fullSignedImage A) t).card : ℝ) := by
  have hcount :
      ((fullSignedImage A \ translateSet (fullSignedImage A) t).card : ℝ) +
        ((overlap A t).card : ℝ) = ((fullSignedImage A).card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter
      (fullSignedImage A) (translateSet (fullSignedImage A) t)
  have htotal :
      2 * ((fullSignedImage A).card : ℝ) =
        (A.card : ℝ) * ((A.card : ℝ) * ((A.card - 1 : ℕ) : ℝ)) + 2 * (A.card : ℝ) := by
    exact_mod_cast twice_signed_support_card hB3
  have hone : 1 ≤ A.card := by omega
  rw [Nat.cast_sub hone] at htotal
  have hover :
      4 * ((overlap A t).card : ℝ) ≤ (W34Energy.energy6 A t : ℝ) + 4 * (A.card : ℝ) ^ 2 := by
    exact_mod_cast four_overlap_le_energy_add A t
  have hgap := W34EnergyGap.energy6_nonzero_gap hB3 hsize ht
  norm_num at htotal
  nlinarith

end W34SupportExpansion
