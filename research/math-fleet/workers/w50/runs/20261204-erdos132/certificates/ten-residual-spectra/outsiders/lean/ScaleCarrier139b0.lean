import ExactCarrier139b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report139b0 : Projective := ⟨5,4,[-1,14,-41,40,-12,1],#[[1,0,0,0,0],[(39/23),(-137/23),(154/23),(-47/23),(4/23)],[(-9/23),(205/23),(-285/23),(94/23),(-8/23)],[(-6/23),(267/23),(-420/23),(147/23),(-13/23)],[0,1,0,0,0]]⟩

theorem normalized139b0 (x : ℝ) (root : series x [-1,14,-41,40,-12,1]=0) :
    atRoot ((1:ℝ)*x) exact139b0.relation=0 ∧
    ∀ j : Fin 5, atRoot ((1:ℝ)*x)
      (exact139b0.equations.getD (geo139b0.old.getD j.val 0) [])=
      (253:ℝ)*series x (report139b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [-1,14,-41,40,-12,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [253,0,0,0,0]=
        (253:ℝ)*series x [1,0,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [429,-1507,1694,-517,44]=
        (253:ℝ)*series x [(39/23),(-137/23),(154/23),(-47/23),(4/23)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-99,2255,-3135,1034,-88]=
        (253:ℝ)*series x [(-9/23),(205/23),(-285/23),(94/23),(-8/23)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-66,2937,-4620,1617,-143]=
        (253:ℝ)*series x [(-6/23),(267/23),(-420/23),(147/23),(-13/23)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,253,0,0,0]=
        (253:ℝ)*series x [0,1,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized139b0
