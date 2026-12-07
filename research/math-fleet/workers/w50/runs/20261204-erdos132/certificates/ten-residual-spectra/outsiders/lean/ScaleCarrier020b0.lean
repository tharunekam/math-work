import ExactCarrier020b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report020b0 : Projective := ⟨6,4,[(11/25),(-26/5),(52/5),-6,1],#[[1,0,0,0],[(43/48),(-27/16),(25/48),(5/48)],[(25/48),(-25/16),(115/48),(-25/48)],[(41/48),(-65/16),(275/48),(-65/48)],[0,1,0,0],[(9/16),(-75/16),(115/16),(-25/16)]]⟩

theorem normalized020b0 (x : ℝ) (root : series x [(11/5),-4,1]=0) :
    atRoot ((5:ℝ)*x) exact020b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((5:ℝ)*x)
      (exact020b0.equations.getD (geo020b0.old.getD j.val 0) [])=
      (30:ℝ)*series x (report020b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((5:ℝ)*x) [55,-20,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (25:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((5:ℝ)*x) [30,0]=
        (30:ℝ)*series x [1,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [-35,11]=
        (30:ℝ)*series x [(43/48),(-27/16),(25/48),(5/48)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-225/8)+x*((-25/8)+x*0))*root
    · change atRoot ((5:ℝ)*x) [-5,5]=
        (30:ℝ)*series x [(25/48),(-25/16),(115/48),(-25/48)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-75/8)+x*((125/8)+x*0))*root
    · change atRoot ((5:ℝ)*x) [5,1]=
        (30:ℝ)*series x [(41/48),(-65/16),(275/48),(-65/48)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-75/8)+x*((325/8)+x*0))*root
    · change atRoot ((5:ℝ)*x) [0,6]=
        (30:ℝ)*series x [0,1,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((5:ℝ)*x) [-45,15]=
        (30:ℝ)*series x [(9/16),(-75/16),(115/16),(-25/16)]
      norm_num [atRoot,series] at root ⊢ <;> linear_combination ((-225/8)+x*((375/8)+x*0))*root

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized020b0
