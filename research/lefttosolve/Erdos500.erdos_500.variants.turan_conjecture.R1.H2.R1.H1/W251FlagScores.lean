import W251Flags

/-! # Exact six-vertex flag scores, in units of 1/(72 × 720) -/

namespace W251Flags

/-- The insertion algorithm enumerates the same labeled graphs in an order that
reduces by structural recursion in the Lean kernel. -/
private theorem totalScore_structural (m : ℕ) :
    totalScore m = ((List.range 6).permutations'.map (slotScore m)).sum :=
  ((List.permutations_perm_permutations' (List.range 6)).map (slotScore m)).sum_eq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H1 : totalScore 78593 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H2 : totalScore 77128 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H3 : totalScore 76984 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H4 : totalScore 77640 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H5 : totalScore 76983 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H6 : totalScore 119631 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H7 : totalScore 228863 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H8 : totalScore 1048575 = 0 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H9 : totalScore 77000 = 216 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H10 : totalScore 78612 = 432 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H11 : totalScore 78595 = 900 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H12 : totalScore 78157 = 2436 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H13 : totalScore 88770 = 1368 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H14 : totalScore 77132 = 1236 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H15 : totalScore 78613 = 1152 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H16 : totalScore 78665 = 144 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H17 : totalScore 78262 = 168 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H18 : totalScore 77006 = 1044 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H19 : totalScore 78031 = 1728 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H20 : totalScore 81684 = 252 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H21 : totalScore 81688 = 804 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H22 : totalScore 88662 = 5364 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H23 : totalScore 81683 = 4584 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H24 : totalScore 81336 = 2856 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H25 : totalScore 81353 = 240 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H26 : totalScore 81737 = 5088 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H27 : totalScore 242467 = 14400 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H28 : totalScore 76991 = 288 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H29 : totalScore 81261 = 3132 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H30 : totalScore 81335 = 288 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H31 : totalScore 229048 = 2304 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H32 : totalScore 241500 = 4608 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H33 : totalScore 81151 = 972 := by
  rw [totalScore_structural]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem score_H34 : totalScore 229047 = 5184 := by
  rw [totalScore_structural]
  decide +kernel

/-- Each representative has nonnegative average flag score. -/
theorem representative_score_nonneg {m : ℕ} (hm : m ∈ W251Six.representatives) :
    0 ≤ totalScore m := by
  simp only [W251Six.representatives, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H5.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H3.symm
  · exact (show (0 : ℤ) ≤ 288 by decide).trans_eq score_H28.symm
  · exact (show (0 : ℤ) ≤ 216 by decide).trans_eq score_H9.symm
  · exact (show (0 : ℤ) ≤ 1044 by decide).trans_eq score_H18.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H2.symm
  · exact (show (0 : ℤ) ≤ 1236 by decide).trans_eq score_H14.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H4.symm
  · exact (show (0 : ℤ) ≤ 1728 by decide).trans_eq score_H19.symm
  · exact (show (0 : ℤ) ≤ 2436 by decide).trans_eq score_H12.symm
  · exact (show (0 : ℤ) ≤ 168 by decide).trans_eq score_H17.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H1.symm
  · exact (show (0 : ℤ) ≤ 900 by decide).trans_eq score_H11.symm
  · exact (show (0 : ℤ) ≤ 432 by decide).trans_eq score_H10.symm
  · exact (show (0 : ℤ) ≤ 1152 by decide).trans_eq score_H15.symm
  · exact (show (0 : ℤ) ≤ 144 by decide).trans_eq score_H16.symm
  · exact (show (0 : ℤ) ≤ 972 by decide).trans_eq score_H33.symm
  · exact (show (0 : ℤ) ≤ 3132 by decide).trans_eq score_H29.symm
  · exact (show (0 : ℤ) ≤ 288 by decide).trans_eq score_H30.symm
  · exact (show (0 : ℤ) ≤ 2856 by decide).trans_eq score_H24.symm
  · exact (show (0 : ℤ) ≤ 240 by decide).trans_eq score_H25.symm
  · exact (show (0 : ℤ) ≤ 4584 by decide).trans_eq score_H23.symm
  · exact (show (0 : ℤ) ≤ 252 by decide).trans_eq score_H20.symm
  · exact (show (0 : ℤ) ≤ 804 by decide).trans_eq score_H21.symm
  · exact (show (0 : ℤ) ≤ 5088 by decide).trans_eq score_H26.symm
  · exact (show (0 : ℤ) ≤ 5364 by decide).trans_eq score_H22.symm
  · exact (show (0 : ℤ) ≤ 1368 by decide).trans_eq score_H13.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H6.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H7.symm
  · exact (show (0 : ℤ) ≤ 5184 by decide).trans_eq score_H34.symm
  · exact (show (0 : ℤ) ≤ 2304 by decide).trans_eq score_H31.symm
  · exact (show (0 : ℤ) ≤ 4608 by decide).trans_eq score_H32.symm
  · exact (show (0 : ℤ) ≤ 14400 by decide).trans_eq score_H27.symm
  · exact (show (0 : ℤ) ≤ 0 by decide).trans_eq score_H8.symm

end W251Flags
