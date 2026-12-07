import RankFiveBoxChart

noncomputable section
open scoped BigOperators

namespace WastlundRankFiveBox3Basis

open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic WastlundRankFiveBoxTransfer
open WastlundRankFiveBoxChart

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem x_basis (v : ℝ) (i : Dim) :
    pull x3 (fun p => ((bounded 0 4 v p : ℝ) : ℂ)) i =
      (1048576 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, x3, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

theorem y_basis (v : ℝ) (i : Dim) :
    pull y3 (fun p => ((unbounded 4 v p : ℝ) : ℂ)) i =
      (1 : ℂ)*(v : ℂ)^i.val := by
  fin_cases i <;> norm_num [pull, entry, y3, bounded, unbounded, Fin.sum_univ_succ]
  all_goals push_cast <;> ring

def multiplier (w : ℂ) : ℂ := (48:ℂ)*w^0 + (26:ℂ)*w^1 + (21:ℂ)*w^2 + (11:ℂ)*w^3 + (6:ℂ)*w^4 + (3:ℂ)*w^5 + (1:ℂ)*w^6

theorem w_basis (w : ℂ) (i : Dim) :
    pull w3 (fun t : Spec => w^t.val) i = multiplier w *
      ((26*((1:ℂ)+2*w))^i.val * (25*((2:ℂ)+1*w))^(10-i.val)) := by
  fin_cases i <;> norm_num [pull, entry, w3, multiplier, Fin.sum_univ_succ] <;> ring

end WastlundRankFiveBox3Basis
