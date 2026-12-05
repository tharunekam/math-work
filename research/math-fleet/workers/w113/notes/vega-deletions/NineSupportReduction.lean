import DoubleApexSupports
import CycleHomLift

open scoped BigOperators
open VegaBalancedCollapse VegaFibreLift
namespace VegaDoubleApex
noncomputable section

def Sparse {V : Type*} [Fintype V] (A : V → V → Prop) [DecidableRel A] (w : V → ℝ) : Prop :=
  ∃ x : V → ℝ, (∀ i,0≤x i ∧ x i≤w i) ∧ (∑ i,x i)=1/2 ∧ VegaTransport.form A x x/2≤1/50

/-- On the 8,183 covered supports it suffices to know the weighted
sparse-half statement for one fixed eleven-vertex double-apex deletion. -/
theorem covered_sparse
    (known : ∀ a : Fin 11 → ℝ, (∀ i,0≤a i) → (∑ i,a i)=1 → Sparse deleted a)
    (w : Fin 13 → ℝ) (nn : ∀ i,0≤w i) (mass : (∑ i,w i)=1) (outside : ¬residual w) :
    Sparse graph w := by
  obtain ⟨r,mem,active⟩ := exists_cover w outside
  have nonneg (i : Fin 11) : 0≤fiber (label r) w i := by
    unfold fiber
    apply Finset.sum_nonneg
    intro v _
    by_cases hv : label r v=i <;> simp [hv,nn v]
  have total := (fiber_mass (label r) w).trans mass
  obtain ⟨y,box,half,sparse⟩ := known (fiber (label r) w) nonneg total
  have forward (v q : Fin 13) (hv : w v≠0) (hq : w q≠0) (he : graph v q) :
      deleted (label r v) (label r q) :=
    preserves mem v q (active v hv) (active q hq) he
  obtain ⟨fit,hm,cost⟩ := VegaHomLift.lift_le (label r) graph deleted w nn forward y box (1/2) half
  exact ⟨conditionalLift (label r) w y,fit,hm,cost.trans sparse⟩

/-- The only additional support patterns for the full fixed graph contain
all nine mandatory vertices and one vertex from each exceptional pair. -/
theorem reduce_to_nine_supports
    (known : ∀ a : Fin 11 → ℝ, (∀ i,0≤a i) → (∑ i,a i)=1 → Sparse deleted a)
    (hard : ∀ w : Fin 13 → ℝ, (∀ i,0≤w i) → (∑ i,w i)=1 → residual w → Sparse graph w)
    (w : Fin 13 → ℝ) (nn : ∀ i,0≤w i) (mass : (∑ i,w i)=1) : Sparse graph w := by
  by_cases r : residual w
  · exact hard w nn mass r
  · exact covered_sparse known w nn mass r

end
end VegaDoubleApex
#print axioms VegaDoubleApex.covered_sparse
#print axioms VegaDoubleApex.reduce_to_nine_supports
