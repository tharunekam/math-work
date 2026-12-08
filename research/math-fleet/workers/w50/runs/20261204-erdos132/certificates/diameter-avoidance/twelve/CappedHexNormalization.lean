import CappedHexFrame
import Eleven5471Trials
import CappedStarCharts

namespace Erdos132.CappedHexNormalization
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldTables.Exceptional.Signature (old)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5471)
open Erdos132.ElevenHexTrials (core vertex delta)
open Erdos132.CappedEleven (Context)
open Erdos132.ReflectedPattern (colour)
theorem old_metric {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} (ctx : Context A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j)) (i j : Fin 7) :
    sqDist (x i.val) (x j.val)=(R 0)^2*(core i.val j.val:ℝ) := by
  have same : ∀k : Fin 7,Erdos132.CappedHexFrame.vertex k=vertex k.val := by decide +kernel
  simpa only [same,Erdos132.TwelveAxial.level,core,delta] using
    Erdos132.CappedHexFrame.core_metric ctx edge i j

theorem old_scale {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ} (ctx : Context A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (k : Fin 3) : (R k.val)^2=(R 0)^2*(Erdos132.ElevenHexTrials.old k:ℝ) := by
  have h1 := old_metric ctx edge (1:Fin 7) (2:Fin 7)
  have h2 := old_metric ctx edge (1:Fin 7) (3:Fin 7)
  have e1 : old word5471 (1:Fin 7) (2:Fin 7)=1 := by decide +kernel
  have e2 : old word5471 (1:Fin 7) (3:Fin 7)=2 := by decide +kernel
  simp only [sqDist,edge (1:Fin 7) 2 (by decide),e1] at h1
  simp only [sqDist,edge (1:Fin 7) 3 (by decide),e2] at h2
  fin_cases k <;> norm_num [Erdos132.ElevenHexTrials.old,core,delta,vertex,List.getD] at h1 h2 ⊢ <;> first | exact h1 | exact h2 | ring


theorem normalized {A : Finset Plane} {x : Nat→Plane} {R : Nat→ℝ}
    (ctx : Context A 7 x R) (table : ∀i j : Fin 7,i<j →
      sqDist (x i.val) (x j.val)=(R (colour (k:=4) (Erdos132.CappedStar.model .hex) i j).val)^2) :
    (R 1)^2=(R 0)^2*4 ∧ (R 2)^2=(R 0)^2*3 := by
  have keys : ∀ i j : Fin 7,i<j →
      old word5471 i j=(colour (k:=4) (Erdos132.CappedStar.model .hex) i j).val ∧
      old word5471 j i=(colour (k:=4) (Erdos132.CappedStar.model .hex) i j).val := by decide +kernel
  have length (i j : Fin 7) (lt : i<j) :
      dist (x i.val) (x j.val)=R (colour (k:=4) (Erdos132.CappedStar.model .hex) i j).val :=
    (sq_eq_sq₀ dist_nonneg (ctx.positive _ (Fin.isLt _)).le).mp (table i j lt)
  have edges (i j : Fin 7) (ne : i≠j) : dist (x i.val) (x j.val)=R (old word5471 i j) := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · rw [(keys i j lt).1]
      exact length i j lt
    · rw [dist_comm,(keys j i gt).2]
      exact length j i gt
  exact ⟨old_scale ctx edges 1,old_scale ctx edges 2⟩

end Erdos132.CappedHexNormalization
#print axioms Erdos132.CappedHexNormalization.normalized
