import FiveGenericOddPoints
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Operations

open Polynomial
open scoped BigOperators
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section
open IntegralTower

/-- The divisor cut out by y-D(x) is the product of its distinct
evaluation ideals whenever the norm polynomial has the displayed split
factorization. Both the norm and the point ideals are the actual ones in
the quadratic coordinate ring. -/
theorem graph_principal_product {k ι:Type*} [Field k] [Fintype ι]
    (P D:k[X]) (c:k) (hc:c≠0) (e:ι→k) (inj:Function.Injective e)
    (fac:P-D^2=C c*(Finset.univ.prod (fun j : ι => X-C (e j)))) :
    (∏j:ι,pointIdeal P (e j) (D.eval (e j)))=
      Ideal.span {ycoord P-algebraMap k[X] (doubleCover P) D} := by
  classical
  let a:=algebraMap k[X] (doubleCover P)
  let z:=ycoord P-a D
  let w:=ycoord P+a D
  let I:=fun j=>pointIdeal P (e j) (D.eval (e j))
  have rel (j:ι):(D.eval (e j))^2=P.eval (e j):=by
    have zero:((Finset.univ.prod (fun i : ι => X-C (e i))):k[X]).eval (e j)=0:=by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have h:=congrArg (Polynomial.eval (e j)) fac
    simp only [eval_sub,eval_pow,eval_mul,eval_C,zero,mul_zero] at h
    exact (sub_eq_zero.mp h).symm
  have prime (j:ι):(I j).IsMaximal:=point_maximal P (e j) _ (rel j)
  have distinct {i j:ι} (neq:i≠j):I i≠I j:=by
    intro H
    have t:xcoord P-scalar P (e i)∈I i:=Submodule.mem_sup_right (Ideal.subset_span rfl)
    rw [H,show I j=RingHom.ker (evalPoint P (e j) _ (rel j)) from point_kernel _ _ _ _] at t
    have zero:e j-e i=0:=by simpa [evalPoint,xcoord,scalar] using t
    exact neq ((inj (sub_eq_zero.mp zero)).symm)
  have prod:(∏j:ι,I j)=⨅j:ι,I j:=by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s:=Finset.univ) (J:=I) (fun i _ j _ neq=>by
        have: (I i).IsMaximal:=prime i
        have: (I j).IsMaximal:=prime j
        exact Ideal.isCoprime_of_isMaximal (distinct neq))
  change (∏j:ι,I j)=Ideal.span {z}
  rw [prod]
  have zn (j:ι):z∈I j:=by
    rw [show I j=RingHom.ker (evalPoint P (e j) _ (rel j)) from point_kernel _ _ _ _]
    change evalPoint P (e j) _ (rel j) z=0
    simp [z,a,evalPoint,ycoord]
  have norm:z*w=a (P-D^2):=by
    have sq:(ycoord P)^2=a P:=by
      change (QuadraticAlgebra.omega:doubleCover P)^2=_
      rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk];rfl
    rw [_root_.map_sub,_root_.map_pow]
    dsimp only [z,w]
    linear_combination sq
  apply le_antisymm
  · intro s hs
    let N:=s.re+s.im*D
    have hr (j:ι):N.eval (e j)=0:=by
      have m:s∈I j:=(iInf_le I j) hs
      rw [show I j=RingHom.ker (evalPoint P (e j) _ (rel j)) from point_kernel _ _ _ _] at m
      simpa [N,evalPoint] using m
    have dvd:(Finset.univ.prod (fun j : ι => X-C (e j)))∣N:=by
      apply Finset.prod_dvd_of_coprime
      · intro i _ j _ neq
        exact pairwise_coprime_X_sub_C inj neq
      · intro j _
        exact dvd_iff_isRoot.mpr (hr j)
    obtain ⟨V,hV⟩:=dvd
    have clear:(P-D^2)*(C c⁻¹*V)=N:=by
      rw [fac,hV]
      calc (C c*(Finset.univ.prod (fun j : ι => X-C (e j))))*(C c⁻¹*V)=
             (C c*C c⁻¹)*((Finset.univ.prod (fun j : ι => X-C (e j)))*V):=by ring
           _=_:=by rw [←_root_.map_mul,mul_inv_cancel₀ hc,C_1,one_mul]
    have dec:s=a N+a s.im*z:=by
      dsimp only [N,z]
      rw [_root_.map_add,_root_.map_mul]
      apply QuadraticAlgebra.ext <;>
        simp [a,ycoord,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring
    apply Ideal.mem_span_singleton.mpr
    refine ⟨w*a (C c⁻¹*V)+a s.im,?_⟩
    calc
      s = a N + a s.im * z := dec
      _ = a ((P - D ^ 2) * (C c⁻¹ * V)) + a s.im * z := by rw [clear]
      _ = z * w * a (C c⁻¹ * V) + a s.im * z := by
        rw [_root_.map_mul, ← norm]
      _ = z * (w * a (C c⁻¹ * V) + a s.im) := by ring
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact (Submodule.mem_iInf I).mpr zn

#print axioms graph_principal_product
end
end BealCM.FiveFibre.GeometricOdd
