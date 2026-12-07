import Mathlib

namespace Erdos132.PentagonalOrbit
open scoped ComplexConjugate

theorem mean_square {n : ℕ} (hn : 1<n) {z : ℂ} (primitive : IsPrimitiveRoot z n)
    (x v : ℂ) (ux : ‖x‖=1) (uv : ‖v‖=1) :
    ∑j∈Finset.range n,‖x-v*z^j‖^2=(n:ℝ)*2 := by
  have un:=Complex.norm_eq_one_of_pow_eq_one primitive.pow_eq_one (by omega:n≠0)
  have base : ∑j∈Finset.range n,z^j=0 := primitive.geom_sum_eq_zero hn
  have bar : ∑j∈Finset.range n,conj (z^j)=0 := by rw [←map_sum,base,map_zero]
  have xx : x*conj x=1 := by rw [Complex.mul_conj',ux];norm_num
  have uu (j:ℕ) : (v*z^j)*conj (v*z^j)=1 := by
    rw [Complex.mul_conj',norm_mul,norm_pow,uv,un,one_pow,one_mul];norm_num
  have each (j : ℕ) : ((‖x-v*z^j‖^2:ℝ):ℂ)=2-(x*conj v)*conj (z^j)-(conj x*v)*z^j := by
    have e:=uu j
    rw [map_mul] at e
    push_cast
    rw [←Complex.mul_conj' (x-v*z^j),map_sub,map_mul]
    linear_combination xx+e
  have result : ((∑j∈Finset.range n,‖x-v*z^j‖^2:ℝ):ℂ)=(n:ℂ)*2 := by
    rw [map_sum]
    simp_rw [each]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,base,bar]
    simp [nsmul_eq_mul]
  exact_mod_cast result

theorem forces_large {n : ℕ} (hn : 1<n) {z : ℂ} (primitive : IsPrimitiveRoot z n)
    (x v : ℂ) (ux : ‖x‖=1) (uv : ‖v‖=1) :
    ∃j<n,2≤‖x-v*z^j‖^2 := by
  by_contra! none
  have sum:=mean_square hn primitive x v ux uv
  have lt : (∑j∈Finset.range n,‖x-v*z^j‖^2)<∑_j∈Finset.range n,(2:ℝ) :=
    Finset.sum_lt_sum (fun i h=>(none i (Finset.mem_range.mp h)).le)
      ⟨0,Finset.mem_range.mpr (by omega),none 0 (by omega)⟩
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at lt
  linarith

end Erdos132.PentagonalOrbit
#print axioms Erdos132.PentagonalOrbit.mean_square
#print axioms Erdos132.PentagonalOrbit.forces_large
