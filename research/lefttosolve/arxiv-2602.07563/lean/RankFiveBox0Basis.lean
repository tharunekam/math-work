import RankFiveBoxChart

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox0Basis

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem x_basis (v : ℝ) (i : Dim) :
    pull x0 (fun p => ((bounded 0 1 v p : ℝ) : ℂ)) i =
      (1 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, x0, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

theorem y_basis (v : ℝ) (i : Dim) :
    pull y0 (fun p => ((bounded 0 1 v p : ℝ) : ℂ)) i =
      (1 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, y0, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

def multiplier (w : ℂ) : ℂ := (261:ℂ)*w^0 + (-4:ℂ)*w^1 + (200:ℂ)*w^2 + (16:ℂ)*w^3 + (94:ℂ)*w^4 + (23:ℂ)*w^5 + (33:ℂ)*w^6 + (16:ℂ)*w^7 + (9:ℂ)*w^8 + (7:ℂ)*w^9 + (2:ℂ)*w^10 + (2:ℂ)*w^11

theorem w_basis (w : ℂ) (i : Dim) :
    pull w0 (fun t : Spec => w^t.val) i = multiplier w *
      ((26*((2:ℂ)+3*w))^i.val * (25*((3:ℂ)+2*w))^(10-i.val)) := by
  fin_cases i <;> norm_num [pull, entry, w0, multiplier, Fin.sum_univ_succ] <;> ring

end WastlundRankFiveBox0Basis
