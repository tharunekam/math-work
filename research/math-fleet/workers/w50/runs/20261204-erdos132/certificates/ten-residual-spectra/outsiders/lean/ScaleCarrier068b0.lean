import ExactCarrier068b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report068b0 : Projective := ⟨6,5,[(1/16),-1,1],#[[1,0],[(1/2),0],[(1/4),0],[(3/4),0],[1,-1],[0,1]]⟩

theorem normalized068b0 (x : ℝ) (root : series x [(1/16),-1,1]=0) :
    atRoot ((16:ℝ)*x) exact068b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((16:ℝ)*x)
      (exact068b0.equations.getD (geo068b0.old.getD j.val 0) [])=
      (64:ℝ)*series x (report068b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((16:ℝ)*x) [16,-16,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (256:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((16:ℝ)*x) [64,0]=
        (64:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [32,0]=
        (64:ℝ)*series x [(1/2),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [16,0]=
        (64:ℝ)*series x [(1/4),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [48,0]=
        (64:ℝ)*series x [(3/4),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [64,-4]=
        (64:ℝ)*series x [1,-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((16:ℝ)*x) [0,4]=
        (64:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized068b0
