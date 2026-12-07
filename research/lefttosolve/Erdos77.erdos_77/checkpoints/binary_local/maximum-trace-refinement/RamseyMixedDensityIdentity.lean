import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace Erdos77Overlap

open Finset

/-- An exact edge-pair identity for opposite-color intersections.
The only assumptions are the two degree decompositions, reversal,
and the ordinary mixed two-edge count. -/
theorem weighted_mixed_identity {V : Type*} [Fintype V] (r b : V → ℤ) (M : V → V → ℤ)
    (deg : ∀ v, r v+b v=(Fintype.card V:ℤ)-1)
    (rev : ∀ u v, M u v - M v u = r u-r v)
    (mixed : (∑ u, ∑ v, M u v) = ∑ u, r u*b u) :
    (∑ u, ∑ v, (1+r u+b v)*M u v) = (∑ u, r u)*(∑ v, b v) := by
  classical
  let N : ℤ := Fintype.card V
  have factor (u v : V) : (1+r u+b v)*M u v=N*M u v+(r u-r v)*M u v := by
    have h : 1+r u+b v=N+(r u-r v) := by have := deg v; dsimp [N]; omega
    rw [h,add_mul]
  have flip : (∑ u, ∑ v, r u * M v u)=(∑ u, ∑ v, r v * M u v) := Finset.sum_comm
  have skew : (∑ u, ∑ v, (r u-r v)*M u v)=(∑ u, ∑ v, r u*(M u v-M v u)) := by
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,flip]
  have independent : (∑ u, ∑ v, r u*r v)=(∑ u, r u)*(∑ v, r v) := by
    simp only [Finset.sum_mul,Finset.mul_sum]
  have repeated : (∑ u, ∑ _v : V, r u*r u)=N*(∑ u, r u*r u) := by
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.mul_sum,N]
  have sumColor : (∑ u, r u)+(∑ u, b u)=N*(N-1) := by
    rw [←Finset.sum_add_distrib]
    simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]
  have sumProd : (∑ u, r u*b u)+(∑ u,r u*r u)=(N-1)*(∑ u,r u) := by
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    have d : r u+b u=N-1 := deg u
    rw [←d]
    ring
  calc
    _ = N*(∑ u, r u*b u)+(∑ u,∑ v, r u*(r u-r v)) := by
      simp_rw [factor,Finset.sum_add_distrib,←Finset.mul_sum,skew,rev,mixed]
    _ = N*((∑ u,r u*b u)+(∑ u,r u*r u))-(∑ u,r u)*(∑ u,r u) := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,repeated,independent]
      ring
    _ = (∑ u,r u)*(N*(N-1))-(∑ u,r u)*(∑ u,r u) := by rw [sumProd]; ring
    _ = _ := by rw [←sumColor]; ring

end Erdos77Overlap

#print axioms Erdos77Overlap.weighted_mixed_identity
