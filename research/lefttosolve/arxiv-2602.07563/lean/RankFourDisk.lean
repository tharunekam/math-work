import RankFourTableIdentity
import RankFourMobius
import RankFourTransfer

noncomputable section

namespace WastlundRankFourDisk

open WastlundRankFourFormula WastlundRankFourRecurrence
open WastlundRankFourTable WastlundRankFourTableIdentity

/-- The rank-four numerator is zero-free on the enlarged closed disk for all
real dimensions in the quadrant. The denominator has poles which this does
not purport to remove. -/
theorem enlarged {m n : ℝ} (hm : 4 ≤ m) (hn : 4 ≤ n) (z : ℂ)
    (hz : ‖z‖ ≤ (43 / 160 : ℝ)*m*n) : rawNumerator (m:ℂ) (n:ℂ) z ≠ 0 := by
  have hmp : 0 < m := by linarith
  have hnp : 0 < n := by linarith
  let w := WastlundRankFourMobius.diskMap (WastlundRankFourMobius.normalized m n z)
  have hd := WastlundRankFourMobius.physical_disk hmp hnp hz
  have hw : ‖w‖ ≤ 1 := hd.2.1
  have hparam : 160*z*(2+w) = 43*(m:ℂ)*(n:ℂ)*(1+2*w) := hd.2.2.2.2
  have ht : z*(160*(2+w)) = 43*((m:ℂ)*(n:ℂ))*(1+2*w) := by
    linear_combination hparam
  have mx : ((m-4 : ℝ) : ℂ) + 4 = (m : ℂ) := by push_cast; ring
  have ny : ((n-4 : ℝ) : ℂ) + 4 = (n : ℂ) := by push_cast; ring
  have he := evaluated ((m-4:ℝ):ℂ) ((n-4:ℝ):ℂ) w
  rw [mx,ny] at he
  have he' := homogenize (m:ℂ) (n:ℂ) z _ _ ht
  have hc := combined_ne_zero (sub_nonneg.mpr hm) (sub_nonneg.mpr hn) w hw
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hmp.ne'
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnp.ne'
  intro hzero
  rw [hzero, mul_zero] at he'
  rw [he'] at he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero hm0 hn0))) hc he.symm

theorem denominator_zero_arg {m n : ℕ} (hm : 4 ≤ m) (hn : 4 ≤ n) :
    denominator m n 0 ≠ 0 := by
  have m0 : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have mi (i : ℕ) (hi : i < 4) : (m:ℂ) - (i:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show m ≠ i by omega))
  have ni (i : ℕ) (hi : i < 4) : (n:ℂ) - (i:ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (show n ≠ i by omega))
  have hm1 : (m:ℂ)-1 ≠ 0 := by simpa using mi 1 (by decide)
  have hm2 : (m:ℂ)-2 ≠ 0 := by simpa using mi 2 (by decide)
  have hm3 : (m:ℂ)-3 ≠ 0 := by simpa using mi 3 (by decide)
  have hn1 : (n:ℂ)-1 ≠ 0 := by simpa using ni 1 (by decide)
  have hn2 : (n:ℂ)-2 ≠ 0 := by simpa using ni 2 (by decide)
  have hn3 : (n:ℂ)-3 ≠ 0 := by simpa using ni 3 (by decide)
  simp [denominator, m0, n0, hm1, hm2, hm3, hn1, hn2, hn3]

/-- Discharges the entire H2 proposition of the upstream R1 reduction. -/
theorem r1_H2 : WastlundRankFourTransfer.recurrenceNonzero := by
  apply WastlundRankFourTransfer.transfer
  intro m n hm hn z hz
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hb : ‖z‖ ≤ (43/160:ℝ)*m*n := hz.trans (by
    have hmn : 0 ≤ (m:ℝ)*n := by positivity
    nlinarith)
  exact div_ne_zero (enlarged hm' hn' z hb) (denominator_zero_arg hm hn)

end WastlundRankFourDisk
