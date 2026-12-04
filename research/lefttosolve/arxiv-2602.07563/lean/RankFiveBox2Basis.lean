import RankFiveBoxChart

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox2Basis

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem x_basis (v : ℝ) (i : Dim) :
    pull x2 (fun p => ((bounded 1 4 v p : ℝ) : ℂ)) i =
      (59049 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, x2, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

theorem y_basis (v : ℝ) (i : Dim) :
    pull y2 (fun p => ((bounded 1 4 v p : ℝ) : ℂ)) i =
      (59049 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, y2, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

def multiplier (w : ℂ) : ℂ := (27:ℂ)*w^0 + (26:ℂ)*w^1 + (20:ℂ)*w^2 + (13:ℂ)*w^3 + (7:ℂ)*w^4 + (3:ℂ)*w^5 + (1:ℂ)*w^6

theorem w_basis (w : ℂ) (i : Dim) :
    pull w2 (fun t : Spec => w^t.val) i = multiplier w *
      ((26*((1:ℂ)+2*w))^i.val * (25*((2:ℂ)+1*w))^(10-i.val)) := by
  fin_cases i <;> norm_num [pull, entry, w2, multiplier, Fin.sum_univ_succ] <;> ring

end WastlundRankFiveBox2Basis
