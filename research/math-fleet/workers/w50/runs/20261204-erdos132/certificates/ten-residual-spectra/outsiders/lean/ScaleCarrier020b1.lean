import ExactCarrier020b1
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report020b1 : Projective := ⟨6,4,[(11/25),(-26/5),(52/5),-6,1],#[[1,0,0,0],[(43/48),(-27/16),(25/48),(5/48)],[(25/48),(-25/16),(115/48),(-25/48)],[(41/48),(-65/16),(275/48),(-65/48)],[0,1,0,0],[(9/16),(-75/16),(115/16),(-25/16)]]⟩

theorem normalized020b1 (x : ℝ) (root : series x [(1/5),-2,1]=0) :
    atRoot ((5:ℝ)*x) exact020b1.relation=0 ∧
    ∀ j : Fin 6, atRoot ((5:ℝ)*x)
      (exact020b1.equations.getD (geo020b1.old.getD j.val 0) [])=
      (20:ℝ)*series x (report020b1.hues.getD j.val []) := by
  constructor
  · change atRoot ((5:ℝ)*x) [5,-10,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (25:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((5:ℝ)*x) [20,0]=
        (20:ℝ)*series x [1,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [15,-1]=
        (20:ℝ)*series x [(43/48),(-27/16),(25/48),(5/48)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-175/12)+x*((-25/12)+x*0))*root
    · change atRoot ((5:ℝ)*x) [5,5]=
        (20:ℝ)*series x [(25/48),(-25/16),(115/48),(-25/48)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-325/12)+x*((125/12)+x*0))*root
    · change atRoot ((5:ℝ)*x) [5,9]=
        (20:ℝ)*series x [(41/48),(-65/16),(275/48),(-65/48)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-725/12)+x*((325/12)+x*0))*root
    · change atRoot ((5:ℝ)*x) [0,4]=
        (20:ℝ)*series x [0,1,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [-5,15]=
        (20:ℝ)*series x [(9/16),(-75/16),(115/16),(-25/16)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-325/4)+x*((125/4)+x*0))*root

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized020b1
