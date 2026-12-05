import ShortDyadicShell
import RokickiDogon606
import RokickiDogon1312
import RokickiDogon2046

/-! Short-orbit consequences of the three published Rokicki–Dogon integer
rulers. The imported square bounds use the authors' actual marks. -/

namespace W91.ShortPublishedDrops

open W91.ExactDoublingObstruction W91.ShortDyadicShell

private theorem first_three (m c : ℕ)
    (h : ∃ j < 3, squareSize (2*(2^j*m))+c < 2*squareSize (2^j*m)) :
    ∃ n ∈ ({m,2*m,4*m} : Finset ℕ), squareSize (2*n)+c < 2*squareSize n := by
  obtain ⟨j,hj,hd⟩ := h
  refine ⟨2^j*m,?_,hd⟩
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl | rfl | rfl <;> norm_num

theorem four_mark_drop :
    ∃ n ∈ ({594,1188,2376} : Finset ℕ), squareSize (2*n)+3 < 2*squareSize n :=
  first_three 594 3 (surplus_witness 594 9 3 3 (by decide) (by decide)
    W91.RokickiDogon606.square_surplus)

theorem two_mark_drop :
    ∃ n ∈ ({1298,2596,5192} : Finset ℕ), squareSize (2*n)+1 < 2*squareSize n :=
  first_three 1298 1 (surplus_witness 1298 13 1 3 (by decide) (by decide)
    W91.RokickiDogon1312.square_surplus)

theorem one_mark_drop :
    ∃ n ∈ ({2030,4060,8120} : Finset ℕ), squareSize (2*n) < 2*squareSize n :=
  first_three 2030 0 (surplus_witness 2030 16 0 3 (by decide) (by decide)
    W91.RokickiDogon2046.square_surplus)

end W91.ShortPublishedDrops
