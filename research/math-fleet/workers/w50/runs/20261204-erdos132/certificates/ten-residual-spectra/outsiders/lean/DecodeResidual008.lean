import ScaleCarrier008b0
import TenPrimaryCore

namespace Erdos132.TenMeasuredCarriers
open Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenUnivariate (horner)
open Erdos132.TenPhysicalRow008 (packet)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem decode008 : Decodes packet := by
  intro t Y hr lengths
  change horner t [16,-20,5]=0 at hr
  have branch0 (h : series t [(16/5),-4,1]=0) :
      ∃ b∈templates,∃ β L : ℝ,0<L ∧ atRoot β b.coverage.relation=0 ∧
        (∀ a : Fin packet.base.palette,atRoot β (atom b.coverage (b.geometry.old.getD a.val 0))=L*Y a) ∧
        (∀ i j : Fin 10,i<j → b.carrier.hue i.val j.val=b.geometry.old.getD
          (@Erdos132.ReflectedPattern.colour 10 packet.base.palette ⟨packet.palette_pos.ne'⟩ packet.base.word i j).val 0) := by
    have mapping:=normalized008b0 t h
    refine ⟨row008b0,by simp [templates],(5:ℝ)*t,20,by norm_num,mapping.1,?_,?_⟩
    · intro a
      rw [show atRoot ((5:ℝ)*t) (atom row008b0.coverage (row008b0.geometry.old.getD a.val 0))=
        (20:ℝ)*series t (report008b0.hues.getD a.val []) from mapping.2 a]
      congr 1
      fin_cases a
      · have e:=lengths ⟨0,by decide⟩
        change (1:ℝ)*Y (0:Fin packet.base.palette)=horner t [1,0] at e
        change series t [1,0]=Y (0:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨1,by decide⟩
        change (1:ℝ)*Y (1:Fin packet.base.palette)=horner t [-1,1] at e
        change series t [-1,1]=Y (1:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨2,by decide⟩
        change (4:ℝ)*Y (2:Fin packet.base.palette)=horner t [-4,5] at e
        change series t [-1,(5/4)]=Y (2:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/4:ℝ)*e
      · have e:=lengths ⟨3,by decide⟩
        change (4:ℝ)*Y (3:Fin packet.base.palette)=horner t [4,-1] at e
        change series t [1,(-1/4)]=Y (3:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/4:ℝ)*e
      · have e:=lengths ⟨4,by decide⟩
        change (4:ℝ)*Y (4:Fin packet.base.palette)=horner t [0,1] at e
        change series t [0,(1/4)]=Y (4:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/4:ℝ)*e
      · have e:=lengths ⟨5,by decide⟩
        change (1:ℝ)*Y (5:Fin packet.base.palette)=horner t [0,1] at e
        change series t [0,1]=Y (5:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
    · decide +kernel
  apply branch0
  norm_num [series,horner] at hr ⊢ <;> linear_combination (1/5:ℝ)*hr

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.decode008
