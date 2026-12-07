import ExactCarrier062b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report062b0 : Projective := ⟨5,4,[-3,9,-6,1],#[[1,0,0],[3,0,0],[6,-5,1],[0,4,-1],[0,1,0]]⟩

theorem normalized062b0 (x : ℝ) (root : series x [-3,9,-6,1]=0) :
    atRoot ((1:ℝ)*x) exact062b0.relation=0 ∧
    ∀ j : Fin 5, atRoot ((1:ℝ)*x)
      (exact062b0.equations.getD (geo062b0.old.getD j.val 0) [])=
      (1:ℝ)*series x (report062b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [-3,9,-6,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [1,0,0]=
        (1:ℝ)*series x [1,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [3,0,0]=
        (1:ℝ)*series x [3,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [6,-5,1]=
        (1:ℝ)*series x [6,-5,1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,4,-1]=
        (1:ℝ)*series x [0,4,-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,1,0]=
        (1:ℝ)*series x [0,1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized062b0
