import FleetHelpers.WeakBipartiteSampling
import FleetHelpers.WeakBipartiteQuadratic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

noncomputable section
namespace FleetHelpers.WeakBipartiteMasks
open Finset WeakBipartiteSix WeakBipartiteSampling WeakBipartiteQuadratic

def weightedSize (p : Fin 8→ℝ) : ℝ := ∑ u,p u*(size u:ℝ)
def weightedCapacity (p : Fin 8→ℝ) : ℝ := ∑ u,∑ v,p u*p v*(capacity u v:ℝ)

theorem expansion (p : Fin 8→ℝ) (a b : ℝ) :
    a*weightedCapacity p+b*weightedSize p=
      3*a*(∑ i,p i)^2 + b*weight (p 7) (p 1) (p 2) (p 4) (p 6+p 5+p 3) -
        a*cost (p 7) (p 1) (p 2) (p 4) (p 6) (p 5) (p 3) := by
  simp only [weightedCapacity,weightedSize,Fin.sum_univ_succ]
  norm_num [capacity,size,three,bit,weight,cost]
  <;> ring

theorem cap (p : Fin 8→ℝ) (pn : ∀ i,0≤p i) (pt : ∑ i,p i=1) (a b : ℝ) :
    4*a*(a*weightedCapacity p+b*weightedSize p)≤12*a^2+5*b^2 := by
  have c := copositive _ _ _ _ _ _ _ (pn 7) (pn 1) (pn 2) (pn 4) (pn 6) (pn 5) (pn 3)
  have e := envelope a b _ _ c
  rw [expansion,pt]
  linarith only [e]

variable {I : Type*} [Fintype I]
def distribution (P : Law I) (g : I→Fin 8) (u : Fin 8) : ℝ :=
  av P fun i=>if g i=u then 1 else 0

theorem sums (P : Law I) (g : I→Fin 8) (f : Fin 8→ℝ) :
    (av P fun i=>f (g i))=∑ u,distribution P g u*f u := by
  classical
  unfold distribution av
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [mul_ite,ite_mul]

theorem dist_normal (P : Law I) (g : I→Fin 8) : ∑ u,distribution P g u=1 := by
  simpa only [const_av,mul_one] using (sums P g (fun _=>1)).symm

theorem dist_nonneg (P : Law I) (g : I→Fin 8) (u : Fin 8) : 0≤distribution P g u := by
  unfold distribution av
  exact sum_nonneg fun i _=>mul_nonneg (P.nonnegative i) (by split <;> norm_num)

theorem expected_cap (P : Law I) (g : I→Fin 8) :
    (av P fun i=>av P fun k=>(capacity (g i) (g k):ℝ))=weightedCapacity (distribution P g) := by
  have h (u : Fin 8) := sums P g (fun v=>(capacity u v:ℝ))
  rw [sums P g (fun u=>av P fun k=>(capacity u (g k):ℝ))]
  apply sum_congr rfl
  intro u _
  rw [h,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

theorem expected_size (P : Law I) (g : I→Fin 8) :
    (av P fun i=>(size (g i):ℝ))=weightedSize (distribution P g) :=
  sums P g (fun u=>(size u:ℝ))

end FleetHelpers.WeakBipartiteMasks
