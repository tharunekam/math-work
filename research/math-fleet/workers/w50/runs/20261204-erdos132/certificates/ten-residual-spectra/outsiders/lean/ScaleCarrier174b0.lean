import ExactCarrier174b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report174b0 : Projective := ⟨6,4,[(1/9),(-4/3),1],#[[1,0],[(4/3),0],[(2/3),0],[(4/3),-1],[0,1],[(1/3),0]]⟩

theorem normalized174b0 (x : ℝ) (root : series x [(1/9),(-4/3),1]=0) :
    atRoot ((9:ℝ)*x) exact174b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((9:ℝ)*x)
      (exact174b0.equations.getD (geo174b0.old.getD j.val 0) [])=
      (27:ℝ)*series x (report174b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((9:ℝ)*x) [9,-12,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (81:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((9:ℝ)*x) [27,0]=
        (27:ℝ)*series x [1,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((9:ℝ)*x) [36,0]=
        (27:ℝ)*series x [(4/3),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((9:ℝ)*x) [18,0]=
        (27:ℝ)*series x [(2/3),0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((9:ℝ)*x) [36,-3]=
        (27:ℝ)*series x [(4/3),-1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((9:ℝ)*x) [0,3]=
        (27:ℝ)*series x [0,1]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((9:ℝ)*x) [9,0]=
        (27:ℝ)*series x [(1/3),0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized174b0
