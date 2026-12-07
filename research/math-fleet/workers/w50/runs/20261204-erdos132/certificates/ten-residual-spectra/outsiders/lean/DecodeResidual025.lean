import ScaleCarrier025b0
import TenPrimaryCore

namespace Erdos132.TenMeasuredCarriers
open Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenUnivariate (horner)
open Erdos132.TenPhysicalRow025 (packet)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem decode025 : Decodes packet := by
  intro t Y hr lengths
  change horner t [1,-18,83,-124,71,-15,1]=0 at hr
  have branch0 (h : series t [1,-18,83,-124,71,-15,1]=0) :
      ∃ b∈templates,∃ β L : ℝ,0<L ∧ atRoot β b.coverage.relation=0 ∧
        (∀ a : Fin packet.base.palette,atRoot β (atom b.coverage (b.geometry.old.getD a.val 0))=L*Y a) ∧
        (∀ i j : Fin 10,i<j → b.carrier.hue i.val j.val=b.geometry.old.getD
          (@Erdos132.ReflectedPattern.colour 10 packet.base.palette ⟨packet.palette_pos.ne'⟩ packet.base.word i j).val 0) := by
    have mapping:=normalized025b0 t h
    refine ⟨row025b0,by simp [templates],(1:ℝ)*t,3445,by norm_num,mapping.1,?_,?_⟩
    · intro a
      rw [show atRoot ((1:ℝ)*t) (atom row025b0.coverage (row025b0.geometry.old.getD a.val 0))=
        (3445:ℝ)*series t (report025b0.hues.getD a.val []) from mapping.2 a]
      congr 1
      fin_cases a
      · have e:=lengths ⟨0,by decide⟩
        change (1:ℝ)*Y (0:Fin packet.base.palette)=horner t [1,0,0,0,0,0] at e
        change series t [1,0,0,0,0,0]=Y (0:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨1,by decide⟩
        change (265:ℝ)*Y (1:Fin packet.base.palette)=horner t [487,-1870,1881,-440,22,1] at e
        change series t [(487/265),(-374/53),(1881/265),(-88/53),(22/265),(1/265)]=Y (1:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/265:ℝ)*e
      · have e:=lengths ⟨2,by decide⟩
        change (265:ℝ)*Y (2:Fin packet.base.palette)=horner t [711,-4485,7933,-4890,1066,-72] at e
        change series t [(711/265),(-897/53),(7933/265),(-978/53),(1066/265),(-72/265)]=Y (2:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/265:ℝ)*e
      · have e:=lengths ⟨3,by decide⟩
        change (265:ℝ)*Y (3:Fin packet.base.palette)=horner t [42,1845,-3834,2445,-533,36] at e
        change series t [(42/265),(369/53),(-3834/265),(489/53),(-533/265),(36/265)]=Y (3:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/265:ℝ)*e
      · have e:=lengths ⟨4,by decide⟩
        change (265:ℝ)*Y (4:Fin packet.base.palette)=horner t [-37,1725,-3626,2635,-622,44] at e
        change series t [(-37/265),(345/53),(-3626/265),(527/53),(-622/265),(44/265)]=Y (4:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/265:ℝ)*e
      · have e:=lengths ⟨5,by decide⟩
        change (1:ℝ)*Y (5:Fin packet.base.palette)=horner t [0,1,0,0,0,0] at e
        change series t [0,1,0,0,0,0]=Y (5:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
    · decide +kernel
  apply branch0
  norm_num [series,horner] at hr ⊢ <;> linear_combination (1/1:ℝ)*hr

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.decode025
