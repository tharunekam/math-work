import ExactCarrier014b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report014b0 : Projective := ⟨6,5,[1,-16,66,-61,1],#[[1,0,0,0],[(47/93),(-169/93),(542/93),(-3/31)],[(-73/93),(866/93),(-733/93),(4/31)],[(37/31),(-659/93),(850/93),(-14/93)],[(-3/31),(376/93),(-425/93),(7/93)],[0,1,0,0]]⟩

theorem normalized014b0 (x : ℝ) (root : series x [1,-16,66,-61,1]=0) :
    atRoot ((1:ℝ)*x) exact014b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((1:ℝ)*x)
      (exact014b0.equations.getD (geo014b0.old.getD j.val 0) [])=
      (93:ℝ)*series x (report014b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [1,-16,66,-61,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [93,0,0,0]=
        (93:ℝ)*series x [1,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [47,-169,542,-9]=
        (93:ℝ)*series x [(47/93),(-169/93),(542/93),(-3/31)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-73,866,-733,12]=
        (93:ℝ)*series x [(-73/93),(866/93),(-733/93),(4/31)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [111,-659,850,-14]=
        (93:ℝ)*series x [(37/31),(-659/93),(850/93),(-14/93)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-9,376,-425,7]=
        (93:ℝ)*series x [(-3/31),(376/93),(-425/93),(7/93)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,93,0,0]=
        (93:ℝ)*series x [0,1,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized014b0
