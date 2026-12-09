import FiveOddPoleFiltration
import FiveDoubleCoverBase

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower

def scalar {R:Type*} [CommRing R] (P:R[X]) : R→+*doubleCover P :=
  (algebraMap R[X] (doubleCover P)).comp C

theorem norm_nonzero {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (hp:P.natDegree=5)
    (z:doubleCover P) (hz:z≠0) : QuadraticAlgebra.norm z≠0 := by
  intro hn
  rw [QuadraticAlgebra.norm_def] at hn
  have h:z.re^2=P*z.im^2:=by linear_combination hn
  by_cases hi:z.im=0
  · exact hz (QuadraticAlgebra.ext (by simpa [hi] using h) hi)
  · have np:P≠0:=by intro e; simp [e] at hp
    have d:=congrArg Polynomial.natDegree h
    rw [natDegree_mul np (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,hp] at d
    omega

theorem pole_scalar_mul {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (c:R) (hc:c≠0)
    (z:doubleCover P) : pole (scalar P c*z)=pole z := by
  have hn : QuadraticAlgebra.norm (scalar P c)=(C c)^2 := by
    simp [scalar,QuadraticAlgebra.norm_def,pow_two]
  unfold pole
  rw [map_mul,hn]
  by_cases e:QuadraticAlgebra.norm z=0
  · simp [e]
  · rw [natDegree_mul (pow_ne_zero _ (C_ne_zero.mpr hc)) e,natDegree_pow,natDegree_C]
    omega

theorem pole_reduce_le {R k:Type*} [CommRing R] [IsDomain R] [CommRing k] [IsDomain k]
    (q:R→+*k) (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hp:P.natDegree=5) (hq:Q.natDegree=5)
    (z:doubleCover P) : pole (doubleCoverMap q P Q eq z)≤pole z := by
  obtain ⟨hr,hi⟩:=(pole_le_iff P hp z (pole z)).mp le_rfl
  apply (pole_le_iff Q hq _ _).mpr
  constructor
  · intro j hj
    change (z.re.map q).coeff j=0
    rw [coeff_map,hr j hj,map_zero]
  · intro j hj
    change (z.im.map q).coeff j=0
    rw [coeff_map,hi j hj,map_zero]

/-- Since the degree of the norm adds on nonzero products, dividing the
linearized power equation forces the new coefficient back into the same
pole bound. The order is a variable natural number. -/
theorem correction_weight {k:Type*} [CommRing k] [IsDomain k] (P:k[X]) (hp:P.natDegree=5)
    (c h q:doubleCover P) (hc:c≠0) (hh:h≠0) (m:ℕ)
    (le:pole (c*h^m*q)≤(m+1)*pole h) : pole q≤pole h := by
  by_cases hq:q=0
  · simp [hq,pole]
  have nc:=norm_nonzero P hp c hc
  have nh:=norm_nonzero P hp h hh
  have nq:=norm_nonzero P hp q hq
  unfold pole at le ⊢
  rw [map_mul,map_mul,map_pow,natDegree_mul (mul_ne_zero nc (pow_ne_zero _ nh)) nq,
    natDegree_mul nc (pow_ne_zero _ nh),natDegree_pow,Nat.add_mul,one_mul] at le
  omega

#print axioms pole_scalar_mul
#print axioms pole_reduce_le
#print axioms correction_weight
end
end BealCM.FiveFibre.OddPole
