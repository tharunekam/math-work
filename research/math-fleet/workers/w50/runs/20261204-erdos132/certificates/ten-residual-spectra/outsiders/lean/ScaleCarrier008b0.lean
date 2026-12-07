import ExactCarrier008b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report008b0 : Projective := ⟨6,5,[(16/5),-4,1],#[[1,0],[-1,1],[-1,(5/4)],[1,(-1/4)],[0,(1/4)],[0,1]]⟩

theorem normalized008b0 (x : ℝ) (root : series x [(16/5),-4,1]=0) :
    atRoot ((5:ℝ)*x) exact008b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((5:ℝ)*x)
      (exact008b0.equations.getD (geo008b0.old.getD j.val 0) [])=
      (20:ℝ)*series x (report008b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((5:ℝ)*x) [80,-20,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (25:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((5:ℝ)*x) [20,0]=
        (20:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [-20,4]=
        (20:ℝ)*series x [-1,1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [-20,5]=
        (20:ℝ)*series x [-1,(5/4)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [20,-1]=
        (20:ℝ)*series x [1,(-1/4)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [0,1]=
        (20:ℝ)*series x [0,(1/4)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [0,4]=
        (20:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized008b0
