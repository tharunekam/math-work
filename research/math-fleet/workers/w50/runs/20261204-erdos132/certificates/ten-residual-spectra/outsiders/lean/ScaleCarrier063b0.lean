import ExactCarrier063b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report063b0 : Projective := ⟨5,4,[(5/16),(-5/4),1],#[[1,0],[(5/4),-1],[(-1/4),1],[1,-1],[0,1]]⟩

theorem normalized063b0 (x : ℝ) (root : series x [(5/16),(-5/4),1]=0) :
    atRoot ((16:ℝ)*x) exact063b0.relation=0 ∧
    ∀ j : Fin 5, atRoot ((16:ℝ)*x)
      (exact063b0.equations.getD (geo063b0.old.getD j.val 0) [])=
      (64:ℝ)*series x (report063b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((16:ℝ)*x) [80,-20,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (256:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((16:ℝ)*x) [64,0]=
        (64:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [80,-4]=
        (64:ℝ)*series x [(5/4),-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [-16,4]=
        (64:ℝ)*series x [(-1/4),1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [64,-4]=
        (64:ℝ)*series x [1,-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [0,4]=
        (64:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized063b0
