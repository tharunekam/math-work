import ExactCarrier219b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report219b0 : Projective := ⟨6,5,[1,-11,45,-84,70,-21,1],#[[1,0,0,0,0,0],[126,-924,2302,-2243,725,-35],[84,-594,1435,-1366,436,-21],[36,-231,518,-469,146,-7],[9,-44,84,-70,21,-1],[0,1,0,0,0,0]]⟩

theorem normalized219b0 (x : ℝ) (root : series x [1,-11,45,-84,70,-21,1]=0) :
    atRoot ((1:ℝ)*x) exact219b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((1:ℝ)*x)
      (exact219b0.equations.getD (geo219b0.old.getD j.val 0) [])=
      (13:ℝ)*series x (report219b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [1,-11,45,-84,70,-21,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [13,0,0,0,0,0]=
        (13:ℝ)*series x [1,0,0,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [1638,-12012,29926,-29159,9425,-455]=
        (13:ℝ)*series x [126,-924,2302,-2243,725,-35]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [1092,-7722,18655,-17758,5668,-273]=
        (13:ℝ)*series x [84,-594,1435,-1366,436,-21]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [468,-3003,6734,-6097,1898,-91]=
        (13:ℝ)*series x [36,-231,518,-469,146,-7]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [117,-572,1092,-910,273,-13]=
        (13:ℝ)*series x [9,-44,84,-70,21,-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,13,0,0,0,0]=
        (13:ℝ)*series x [0,1,0,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized219b0
