import ExactCarrier004b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report004b0 : Projective := ⟨6,5,[1,-86,91,-26,1],#[[1,0,0,0],[(28/61),(-402/61),(239/61),(-10/61)],[(9/61),(613/122),(-269/122),(11/122)],[(33/122),(463/122),(-239/122),(5/61)],[(-10/61),(1015/61),(-508/61),(21/61)],[0,1,0,0]]⟩

theorem normalized004b0 (x : ℝ) (root : series x [1,-86,91,-26,1]=0) :
    atRoot ((1:ℝ)*x) exact004b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((1:ℝ)*x)
      (exact004b0.equations.getD (geo004b0.old.getD j.val 0) [])=
      (122:ℝ)*series x (report004b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [1,-86,91,-26,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [122,0,0,0]=
        (122:ℝ)*series x [1,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [56,-804,478,-20]=
        (122:ℝ)*series x [(28/61),(-402/61),(239/61),(-10/61)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [18,613,-269,11]=
        (122:ℝ)*series x [(9/61),(613/122),(-269/122),(11/122)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [33,463,-239,10]=
        (122:ℝ)*series x [(33/122),(463/122),(-239/122),(5/61)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-20,2030,-1016,42]=
        (122:ℝ)*series x [(-10/61),(1015/61),(-508/61),(21/61)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,122,0,0]=
        (122:ℝ)*series x [0,1,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized004b0
