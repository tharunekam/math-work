import ExactCarrier019b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report019b0 : Projective := ⟨5,4,[1,-18,1],#[[1,0],[(1/2),(1/2)],[(3/8),(1/8)],[(1/8),(3/8)],[0,1]]⟩

theorem normalized019b0 (x : ℝ) (root : series x [1,-18,1]=0) :
    atRoot ((1:ℝ)*x) exact019b0.relation=0 ∧
    ∀ j : Fin 5, atRoot ((1:ℝ)*x)
      (exact019b0.equations.getD (geo019b0.old.getD j.val 0) [])=
      (40:ℝ)*series x (report019b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [1,-18,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [40,0]=
        (40:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [20,20]=
        (40:ℝ)*series x [(1/2),(1/2)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [15,5]=
        (40:ℝ)*series x [(3/8),(1/8)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [5,15]=
        (40:ℝ)*series x [(1/8),(3/8)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,40]=
        (40:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized019b0
