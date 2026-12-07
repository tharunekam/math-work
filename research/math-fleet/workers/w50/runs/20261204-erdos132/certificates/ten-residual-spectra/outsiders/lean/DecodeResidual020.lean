import ScaleCarrier020b0
import ScaleCarrier020b1
import TenPrimaryCore

namespace Erdos132.TenMeasuredCarriers
open Erdos132.ReportedResidualSpectra
open Erdos132.ResidualCarrierIdentities
open Erdos132.TenUnivariate (horner)
open Erdos132.TenPhysicalRow020 (packet)
set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem decode020 : Decodes packet := by
  intro t Y hr lengths
  change horner t [11,-130,260,-150,25]=0 at hr
  have branch0 (h : series t [(11/5),-4,1]=0) :
      ∃ b∈templates,∃ β L : ℝ,0<L ∧ atRoot β b.coverage.relation=0 ∧
        (∀ a : Fin packet.base.palette,atRoot β (atom b.coverage (b.geometry.old.getD a.val 0))=L*Y a) ∧
        (∀ i j : Fin 10,i<j → b.carrier.hue i.val j.val=b.geometry.old.getD
          (@Erdos132.ReflectedPattern.colour 10 packet.base.palette ⟨packet.palette_pos.ne'⟩ packet.base.word i j).val 0) := by
    have mapping:=normalized020b0 t h
    refine ⟨row020b0,by simp [templates],(5:ℝ)*t,30,by norm_num,mapping.1,?_,?_⟩
    · intro a
      rw [show atRoot ((5:ℝ)*t) (atom row020b0.coverage (row020b0.geometry.old.getD a.val 0))=
        (30:ℝ)*series t (report020b0.hues.getD a.val []) from mapping.2 a]
      congr 1
      fin_cases a
      · have e:=lengths ⟨0,by decide⟩
        change (1:ℝ)*Y (0:Fin packet.base.palette)=horner t [1,0,0,0] at e
        change series t [1,0,0,0]=Y (0:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨1,by decide⟩
        change (48:ℝ)*Y (1:Fin packet.base.palette)=horner t [43,-81,25,5] at e
        change series t [(43/48),(-27/16),(25/48),(5/48)]=Y (1:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/48:ℝ)*e
      · have e:=lengths ⟨2,by decide⟩
        change (48:ℝ)*Y (2:Fin packet.base.palette)=horner t [25,-75,115,-25] at e
        change series t [(25/48),(-25/16),(115/48),(-25/48)]=Y (2:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/48:ℝ)*e
      · have e:=lengths ⟨3,by decide⟩
        change (48:ℝ)*Y (3:Fin packet.base.palette)=horner t [41,-195,275,-65] at e
        change series t [(41/48),(-65/16),(275/48),(-65/48)]=Y (3:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/48:ℝ)*e
      · have e:=lengths ⟨4,by decide⟩
        change (1:ℝ)*Y (4:Fin packet.base.palette)=horner t [0,1,0,0] at e
        change series t [0,1,0,0]=Y (4:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨5,by decide⟩
        change (16:ℝ)*Y (5:Fin packet.base.palette)=horner t [9,-75,115,-25] at e
        change series t [(9/16),(-75/16),(115/16),(-25/16)]=Y (5:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/16:ℝ)*e
    · decide +kernel
  have branch1 (h : series t [(1/5),-2,1]=0) :
      ∃ b∈templates,∃ β L : ℝ,0<L ∧ atRoot β b.coverage.relation=0 ∧
        (∀ a : Fin packet.base.palette,atRoot β (atom b.coverage (b.geometry.old.getD a.val 0))=L*Y a) ∧
        (∀ i j : Fin 10,i<j → b.carrier.hue i.val j.val=b.geometry.old.getD
          (@Erdos132.ReflectedPattern.colour 10 packet.base.palette ⟨packet.palette_pos.ne'⟩ packet.base.word i j).val 0) := by
    have mapping:=normalized020b1 t h
    refine ⟨row020b1,by simp [templates],(5:ℝ)*t,20,by norm_num,mapping.1,?_,?_⟩
    · intro a
      rw [show atRoot ((5:ℝ)*t) (atom row020b1.coverage (row020b1.geometry.old.getD a.val 0))=
        (20:ℝ)*series t (report020b1.hues.getD a.val []) from mapping.2 a]
      congr 1
      fin_cases a
      · have e:=lengths ⟨0,by decide⟩
        change (1:ℝ)*Y (0:Fin packet.base.palette)=horner t [1,0,0,0] at e
        change series t [1,0,0,0]=Y (0:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨1,by decide⟩
        change (48:ℝ)*Y (1:Fin packet.base.palette)=horner t [43,-81,25,5] at e
        change series t [(43/48),(-27/16),(25/48),(5/48)]=Y (1:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/48:ℝ)*e
      · have e:=lengths ⟨2,by decide⟩
        change (48:ℝ)*Y (2:Fin packet.base.palette)=horner t [25,-75,115,-25] at e
        change series t [(25/48),(-25/16),(115/48),(-25/48)]=Y (2:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/48:ℝ)*e
      · have e:=lengths ⟨3,by decide⟩
        change (48:ℝ)*Y (3:Fin packet.base.palette)=horner t [41,-195,275,-65] at e
        change series t [(41/48),(-65/16),(275/48),(-65/48)]=Y (3:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/48:ℝ)*e
      · have e:=lengths ⟨4,by decide⟩
        change (1:ℝ)*Y (4:Fin packet.base.palette)=horner t [0,1,0,0] at e
        change series t [0,1,0,0]=Y (4:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/1:ℝ)*e
      · have e:=lengths ⟨5,by decide⟩
        change (16:ℝ)*Y (5:Fin packet.base.palette)=horner t [9,-75,115,-25] at e
        change series t [(9/16),(-75/16),(115/16),(-25/16)]=Y (5:Fin packet.base.palette)
        norm_num [horner,series] at e ⊢ <;> linear_combination (-1/16:ℝ)*e
    · decide +kernel
  have zero : series t [(11/5),-4,1] * series t [(1/5),-2,1]=0 := by
    norm_num [series,horner] at hr ⊢ <;> linear_combination (1/25:ℝ)*hr
  exact (mul_eq_zero.mp zero).elim branch0 branch1

end Erdos132.TenMeasuredCarriers
#print axioms Erdos132.TenMeasuredCarriers.decode020
