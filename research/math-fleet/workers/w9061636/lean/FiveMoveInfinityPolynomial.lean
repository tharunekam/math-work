import FiveDoubleCoverBase
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

open Polynomial
namespace BealCM.FiveFibre.GeometricOdd
noncomputable section

def quinticTail {R:Type*} [CommRing R] (P:R[X]) (u:R) : R[X]:=
  C (P.coeff 0)+
  C (P.coeff 1+u*P.coeff 0)*X+
  C (P.coeff 2+u*P.coeff 1+u^2*P.coeff 0)*X^2+
  C (P.coeff 3+u*P.coeff 2+u^2*P.coeff 1+u^3*P.coeff 0)*X^3+
  C (P.coeff 4+u*P.coeff 3+u^2*P.coeff 2+u^3*P.coeff 1+u^4*P.coeff 0)*X^4+
  C (P.coeff 5+u*P.coeff 4+u^2*P.coeff 3+u^3*P.coeff 2+u^4*P.coeff 1+u^5*P.coeff 0)*X^5

def quinticLead {R:Type*} [CommRing R] (P:R[X]) (u:R) : R:=
  P.coeff 5+u*P.coeff 4+u^2*P.coeff 3+u^3*P.coeff 2+u^4*P.coeff 1+u^5*P.coeff 0

private theorem quintic_expansion {R:Type*} [CommRing R] (P:R[X]) (deg:P.natDegree≤5) :
    P=C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2+C (P.coeff 3)*X^3+
      C (P.coeff 4)*X^4+C (P.coeff 5)*X^5 := by
  have e:=P.as_sum_range_C_mul_X_pow' (show P.natDegree<6 by omega)
  simpa [Finset.sum_range_succ] using e

/-- Factoring out the nonintegral root 1/u leaves an integral quintic.
All six coefficients are given by the finite geometric recurrence. -/
theorem quintic_tail_factor {R:Type*} [CommRing R] (P:R[X]) (deg:P.natDegree≤5) (u:R) :
    P-C (u*quinticLead P u)*X^6=(1-C u*X)*quinticTail P u := by
  conv_lhs => rw [quintic_expansion P deg]
  simp only [quinticLead,quinticTail,map_add,map_mul,map_pow]
  ring

theorem quintic_tail_reduction {R k:Type*} [CommRing R] [CommRing k]
    (q:R→+*k) (P:R[X]) (deg:P.natDegree≤5) (u:R) (zero:q u=0) :
    (quinticTail P u).map q=P.map q := by
  have cf (j:ℕ):q (P.coeff j)=(P.map q).coeff j:=by simp
  change (quinticTail P u).map q=P.map q
  simp only [quinticTail,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,map_X]
  simp only [map_add,map_mul,map_pow,zero,zero_pow (by decide:1≠0),zero_pow (by decide:2≠0),
    zero_pow (by decide:3≠0),zero_pow (by decide:4≠0),zero_pow (by decide:5≠0),zero_mul,add_zero]
  simp_rw [cf]
  exact (quintic_expansion (P.map q) (natDegree_map_le.trans deg)).symm

/-- The tail leading coefficient is a unit, and its monic scaling
reduces to the original monic quintic. -/
theorem normalized_tail {R k:Type*} [CommRing R] [Field k] (q:R→+*k) [IsLocalHom q]
    (P:R[X]) (mon:P.Monic) (deg:P.natDegree=5) (u:R) (zero:q u=0) :
    ∃v:Rˣ,(v:R)=quinticLead P u ∧
      (C (↑v⁻¹:R)*quinticTail P u).map q=P.map q := by
  have lead:q (quinticLead P u)=1:=by
    have e:P.coeff 5=1:=by rw [←deg];exact mon.coeff_natDegree
    simp [quinticLead,zero,e]
  have unit:IsUnit (quinticLead P u):=(isUnit_map_iff q _).mp (by rw [lead];exact isUnit_one)
  obtain ⟨v,hv⟩:=unit
  refine ⟨v,hv,?_⟩
  have inv:q (↑v⁻¹:R)=1:=by
    have h:=congrArg q (Units.val_inv v)
    rw [map_mul,map_one,hv,lead,one_mul] at h
    exact h
  rw [Polynomial.map_mul,map_C,quintic_tail_reduction q P (by omega) u zero,inv,C_1,one_mul]

/-- The reciprocal coordinate of any point on the generic quintic gives
the exact scalar factor needed to move that point into the divisor of
y minus a degree-three polynomial. -/
theorem point_tail_relation {K:Type*} [Field K] (P:K[X]) (deg:P.natDegree≤5)
    (x y u:K) (inv:x*u=1) (point:y^2=P.eval x) :
    (y*u^3)^2=u*quinticLead P u := by
  have e:=congrArg (fun F:K[X]=>F.eval x) (quintic_tail_factor P deg u)
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,eval_one] at e
  have ux:u*x=1:=by rw [mul_comm];exact inv
  rw [ux,sub_self,zero_mul] at e
  have yp:y^2=(u*quinticLead P u)*x^6:=by rw [point];linear_combination e
  calc (y*u^3)^2=y^2*u^6:=by ring
       _=((u*quinticLead P u)*x^6)*u^6:=by rw [yp]
       _=(u*quinticLead P u)*(x*u)^6:=by ring
       _=u*quinticLead P u:=by rw [inv];ring

#print axioms quintic_tail_factor
#print axioms normalized_tail
#print axioms point_tail_relation
end
end BealCM.FiveFibre.GeometricOdd
