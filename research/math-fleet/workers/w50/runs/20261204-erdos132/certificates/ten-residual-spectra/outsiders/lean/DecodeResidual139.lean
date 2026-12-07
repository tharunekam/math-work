import ScaleCarrier139b0
import TenPrimaryCore

namespace Erdos132.TenMeasuredCarriers
open Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenUnivariate (horner)
open Erdos132.TenPhysicalRow139 (packet)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem decode139 : Decodes packet := by
  intro t Y hr lengths
  change horner t [-1,14,-41,40,-12,1]=0 at hr
  have branch0 (h : series t [-1,14,-41,40,-12,1]=0) :
      ∃ b∈templates,∃ β L : ℝ,0<L ∧ atRoot β b.coverage.relation=0 ∧
        (∀ a : Fin packet.base.palette,atRoot β (atom b.coverage (b.geometry.old.getD a.val 0))=L*Y a) ∧
        (∀ i j : Fin 10,i<j → b.carrier.hue i.val j.val=b.geometry.old.getD
          (@Erdos132.ReflectedPattern.colour 10 packet.base.palette ⟨packet.palette_pos.ne'⟩ packet.base.word i j).val 0) := by
    have mapping:=normalized139b0 t h
    refine ⟨row139b0,by simp [templates],(1:ℝ)*t,253,by norm_num,mapping.1,?_,?_⟩
    · intro a
      rw [show atRoot ((1:ℝ)*t) (atom row139b0.coverage (row139b0.geometry.old.getD a.val 0))=
        (253:ℝ)*series t (report139b0.hues.getD a.val []) from mapping.2 a]
      congr 1
      fin_cases a
      · have e:=lengths ⟨0,by decide⟩
        change (1:ℝ)*Y (0:Fin packet.base.palette)=horner t [1,0,0,0,0] at e
        change series t [1,0,0,0,0]=Y (0:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨1,by decide⟩
        change (23:ℝ)*Y (1:Fin packet.base.palette)=horner t [39,-137,154,-47,4] at e
        change series t [(39/23),(-137/23),(154/23),(-47/23),(4/23)]=Y (1:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/23:ℝ)*e
      · have e:=lengths ⟨2,by decide⟩
        change (23:ℝ)*Y (2:Fin packet.base.palette)=horner t [-9,205,-285,94,-8] at e
        change series t [(-9/23),(205/23),(-285/23),(94/23),(-8/23)]=Y (2:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/23:ℝ)*e
      · have e:=lengths ⟨3,by decide⟩
        change (23:ℝ)*Y (3:Fin packet.base.palette)=horner t [-6,267,-420,147,-13] at e
        change series t [(-6/23),(267/23),(-420/23),(147/23),(-13/23)]=Y (3:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/23:ℝ)*e
      · have e:=lengths ⟨4,by decide⟩
        change (1:ℝ)*Y (4:Fin packet.base.palette)=horner t [0,1,0,0,0] at e
        change series t [0,1,0,0,0]=Y (4:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
    · decide +kernel
  apply branch0
  norm_num [series,horner] at hr ⊢ <;> linear_combination (1/1:ℝ)*hr

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.decode139
