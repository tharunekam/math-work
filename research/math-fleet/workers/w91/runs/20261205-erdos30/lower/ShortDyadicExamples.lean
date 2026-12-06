import ShortDyadicShell
import CertifiedExactRulers
import PrimePowerIntervals

namespace W91.ShortDyadicExamples

open W91.ExactDoublingObstruction W91.ShortDyadicShell

private theorem thirteen_at_eleven : 13 ≤ squareSize 11 :=
  W91.CertifiedExactRulers.thirteen_le_h_one_hundred_eighteen.trans
    (W38.PrimePowerIntervals.max_interval_mono (by decide : 118 ≤ 11^2))

theorem strict_drop_at_eleven_or_twenty_two :
    squareSize 22 < 2*squareSize 11 ∨ squareSize 44 < 2*squareSize 22 := by
  obtain ⟨j,hj,h⟩ := surplus_witness 11 2 0 2 (by decide) (by decide) thirteen_at_eleven
  rcases (show j=0 ∨ j=1 by omega) with rfl | rfl
  · norm_num at h
    exact Or.inl h
  · norm_num at h
    exact Or.inr h

/-- Some one of the four indicated roots has a shortfall of at least two. -/
theorem two_mark_drop :
    ∃ n ∈ ({11,22,44,88} : Finset ℕ), squareSize (2*n)+1 < 2*squareSize n := by
  obtain ⟨j,hj,h⟩ := surplus_witness 11 1 1 4 (by decide) (by decide) thirteen_at_eleven
  refine ⟨2^j*11,?_,h⟩
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl | rfl <;> decide

end W91.ShortDyadicExamples
