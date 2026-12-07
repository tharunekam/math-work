import ExactCarrier153b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report153b0 : Projective := ⟨6,2,[(1/4),-2,1],#[[1,0],[2,-1],[0,1],[(3/2),0],[(1/2),0],[2,0]]⟩

theorem normalized153b0 (x : ℝ) (root : series x [(1/4),-2,1]=0) :
    atRoot ((4:ℝ)*x) exact153b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((4:ℝ)*x)
      (exact153b0.equations.getD (geo153b0.old.getD j.val 0) [])=
      (8:ℝ)*series x (report153b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((4:ℝ)*x) [4,-8,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (16:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((4:ℝ)*x) [8,0]=
        (8:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((4:ℝ)*x) [16,-2]=
        (8:ℝ)*series x [2,-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((4:ℝ)*x) [0,2]=
        (8:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((4:ℝ)*x) [12,0]=
        (8:ℝ)*series x [(3/2),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((4:ℝ)*x) [4,0]=
        (8:ℝ)*series x [(1/2),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((4:ℝ)*x) [16,0]=
        (8:ℝ)*series x [2,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized153b0
