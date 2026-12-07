import ExactCarrier025b0
import ResidualReportedSeries

namespace Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualScreen
set_option maxHeartbeats 0

def report025b0 : Projective := ⟨6,5,[1,-18,83,-124,71,-15,1],#[[1,0,0,0,0,0],[(487/265),(-374/53),(1881/265),(-88/53),(22/265),(1/265)],[(711/265),(-897/53),(7933/265),(-978/53),(1066/265),(-72/265)],[(42/265),(369/53),(-3834/265),(489/53),(-533/265),(36/265)],[(-37/265),(345/53),(-3626/265),(527/53),(-622/265),(44/265)],[0,1,0,0,0,0]]⟩

theorem normalized025b0 (x : ℝ) (root : series x [1,-18,83,-124,71,-15,1]=0) :
    atRoot ((1:ℝ)*x) exact025b0.relation=0 ∧
    ∀ j : Fin 6, atRoot ((1:ℝ)*x)
      (exact025b0.equations.getD (geo025b0.old.getD j.val 0) [])=
      (3445:ℝ)*series x (report025b0.hues.getD j.val []) := by
  constructor
  · change atRoot ((1:ℝ)*x) [1,-18,83,-124,71,-15,1]=0
    norm_num [atRoot,series] at root ⊢
    linear_combination (1:ℝ)*root
  · intro j
    fin_cases j
    · change atRoot ((1:ℝ)*x) [3445,0,0,0,0,0]=
        (3445:ℝ)*series x [1,0,0,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [6331,-24310,24453,-5720,286,13]=
        (3445:ℝ)*series x [(487/265),(-374/53),(1881/265),(-88/53),(22/265),(1/265)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [9243,-58305,103129,-63570,13858,-936]=
        (3445:ℝ)*series x [(711/265),(-897/53),(7933/265),(-978/53),(1066/265),(-72/265)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [546,23985,-49842,31785,-6929,468]=
        (3445:ℝ)*series x [(42/265),(369/53),(-3834/265),(489/53),(-533/265),(36/265)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [-481,22425,-47138,34255,-8086,572]=
        (3445:ℝ)*series x [(-37/265),(345/53),(-3626/265),(527/53),(-622/265),(44/265)]
      norm_num [atRoot,series] at root ⊢ <;> ring
    · change atRoot ((1:ℝ)*x) [0,3445,0,0,0,0]=
        (3445:ℝ)*series x [0,1,0,0,0,0]
      norm_num [atRoot,series] at root ⊢ <;> ring

end Erdos132.ReportedResidualSpectra
#print axioms Erdos132.ReportedResidualSpectra.normalized025b0
