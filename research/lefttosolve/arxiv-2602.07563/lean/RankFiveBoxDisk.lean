import RankFiveBox0Disk
import RankFiveBox1Disk
import RankFiveBox2Disk
import RankFiveBox3Disk
import RankFiveBox4Disk

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBoxDisk

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536

theorem raw_swap : ∀ i j k : Dim, lookup raw i j k = lookup raw j i k := by decide +kernel

private theorem symmetry (x y : ℝ) (u : ℂ) :
    pair (lookup raw : Source) (fun i => (x:ℂ)^i.val) (fun i => (y:ℂ)^i.val) (fun i => u^i.val) =
    pair (lookup raw : Source) (fun i => (y:ℂ)^i.val) (fun i => (x:ℂ)^i.val) (fun i => u^i.val) := by
  simp only [pair, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [raw_swap i j k]
  ring

private theorem ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    pair (lookup raw : Source) (fun i => (x:ℂ)^i.val) (fun i => (y:ℂ)^i.val) (fun i => u^i.val) ≠ 0 := by
  by_cases h4 : y ≤ 4
  · by_cases h1 : y ≤ 1
    · exact WastlundRankFiveBox0Disk.disk x y hx (hxy.trans h1) (hx.trans hxy) h1 u hu
    · by_cases hx1 : x ≤ 1
      · exact WastlundRankFiveBox1Disk.disk x y hx hx1 (le_of_not_ge h1) h4 u hu
      · exact WastlundRankFiveBox2Disk.disk x y (le_of_not_ge hx1) (hxy.trans h4)
          (le_of_not_ge h1) h4 u hu
  · by_cases hx4 : x ≤ 4
    · exact WastlundRankFiveBox3Disk.disk x y hx hx4 (le_of_not_ge h4) u hu
    · exact WastlundRankFiveBox4Disk.disk x y (le_of_not_ge hx4) (le_of_not_ge h4) u hu

/-- All real rectangular dimensions, with the spectral argument normalized by 5/(mn).
The finite integer tensor in this declaration is the canonical rank-five
coefficient table from the original recurrence. -/
theorem closed {m n : ℝ} (hm : 5 ≤ m) (hn : 5 ≤ n) (u : ℂ) (hu : ‖u‖ ≤ (26/25 : ℝ)) :
    numerator m n u ≠ 0 := by
  unfold numerator
  by_cases h : m ≤ n
  · exact ordered (sub_nonneg.mpr hm) (sub_le_sub_right h 5) u hu
  · rw [symmetry]
    exact ordered (sub_nonneg.mpr hn) (sub_le_sub_right (le_of_not_ge h) 5) u hu

end WastlundRankFiveBoxDisk
