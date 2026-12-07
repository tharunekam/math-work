import RankFiveBoxChart

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox1Basis

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem x_basis (v : ℝ) (i : Dim) :
    pull x1 (fun p => ((bounded 0 1 v p : ℝ) : ℂ)) i =
      (1 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, x1, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

theorem y_basis (v : ℝ) (i : Dim) :
    pull y1 (fun p => ((bounded 1 4 v p : ℝ) : ℂ)) i =
      (59049 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, y1, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

def multiplier (w : ℂ) : ℂ := (10:ℂ)*w^0 + (-7:ℂ)*w^1 + (9:ℂ)*w^2 + (-5:ℂ)*w^3 + (4:ℂ)*w^4 + (-2:ℂ)*w^5 + (1:ℂ)*w^6

theorem w_basis (w : ℂ) (i : Dim) :
    pull w1 (fun t : Spec => w^t.val) i = multiplier w *
      ((26*((2:ℂ)+3*w))^i.val * (25*((3:ℂ)+2*w))^(10-i.val)) := by
  fin_cases i <;> norm_num [pull, entry, w1, multiplier, Fin.sum_univ_succ] <;> ring

end WastlundRankFiveBox1Basis
