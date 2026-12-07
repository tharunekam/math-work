import ExactCarrier226b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report226b0 : Projective := ⟨6,5,[1,-4,1],#[[1,0],[4,0],[3,0],[4,-1],[2,0],[0,1]]⟩

theorem normalized226b0 (x : ℝ) (root : series x [1,-4,1]=0) :
    atRoot ((1:ℝ)*x) exact226b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((1:ℝ)*x)
      (exact226b0.equations.getD (geo226b0.old.getD j.val 0) [])=
      (1:ℝ)*series x (report226b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [1,-4,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [1,0]=
        (1:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [4,0]=
        (1:ℝ)*series x [4,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [3,0]=
        (1:ℝ)*series x [3,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [4,-1]=
        (1:ℝ)*series x [4,-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [2,0]=
        (1:ℝ)*series x [2,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,1]=
        (1:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized226b0
