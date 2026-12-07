import ExactCarrier037b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report037b0 : Projective := ⟨6,5,[4,-8,1],#[[1,0],[-1,2],[0,(3/2)],[0,2],[0,(1/2)],[0,1]]⟩

theorem normalized037b0 (x : ℝ) (root : series x [4,-8,1]=0) :
    atRoot ((1:ℝ)*x) exact037b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((1:ℝ)*x)
      (exact037b0.equations.getD (geo037b0.old.getD j.val 0) [])=
      (2:ℝ)*series x (report037b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [4,-8,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [2,0]=
        (2:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-2,4]=
        (2:ℝ)*series x [-1,2]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,3]=
        (2:ℝ)*series x [0,(3/2)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,4]=
        (2:ℝ)*series x [0,2]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,1]=
        (2:ℝ)*series x [0,(1/2)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,2]=
        (2:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized037b0
