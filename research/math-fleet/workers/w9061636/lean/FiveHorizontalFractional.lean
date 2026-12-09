import FiveHorizontalConjugatePair
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.ClassGroup.Basic

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- The odd polynomial degree guarantees that the integral affine model
is a domain over every coefficient domain, including the normalized base. -/
theorem odd_chart_domain {R:Type*} [CommRing R] [IsDomain R] (P:R[X]) (deg:P.natDegree=5) :
    IsDomain (QuadraticAlgebra R[X] P 0) := by
  let B:=QuadraticAlgebra R[X] P 0
  have hP:P≠0:=by intro e; simp [e] at deg
  have nz (z:B) (h:QuadraticAlgebra.norm z=0) : z=0 := by
    rw [QuadraticAlgebra.norm_def] at h
    have H : z.re^2=P*z.im^2 := by linear_combination h
    by_cases hi:z.im=0
    · exact QuadraticAlgebra.ext (by simpa [hi] using H) hi
    · have d:=congrArg Polynomial.natDegree H
      rw [natDegree_mul hP (pow_ne_zero _ hi),natDegree_pow,natDegree_pow,deg] at d
      omega
  letI : NoZeroDivisors B := {
    eq_zero_or_eq_zero_of_mul_eq_zero := by
      intro a b h
      have e:=congrArg QuadraticAlgebra.norm h
      rw [map_mul,QuadraticAlgebra.norm_zero] at e
      exact (mul_eq_zero.mp e).imp (nz a) (nz b) }
  infer_instance

/-- Each integral point-ideal is an actual unit in the fractional-ideal
monoid. The total space has dimension two; no Dedekind hypothesis on the
surface is used. -/
theorem horizontal_fractional_units {R:Type*} [CommRing R] [IsDomain R]
    (P:R[X]) (deg:P.natDegree=5) (u v:R) (hv:v^2=P.eval u) (hp:IsUnit (P.derivative.eval u)) :
    let B:=QuadraticAlgebra R[X] P 0
    letI : IsDomain B:=odd_chart_domain P deg
    let f:=algebraMap R[X] B
    let t:=f (X-C u)
    let y:B:=QuadraticAlgebra.omega
    let I:Ideal B:=Ideal.span {y-f (C v)} ⊔ Ideal.span {t}
    let J:Ideal B:=Ideal.span {y+f (C v)} ⊔ Ideal.span {t}
    let Bf:=FractionalIdeal (nonZeroDivisors B) (FractionRing B)
    IsUnit (I:Bf) ∧ IsUnit (J:Bf) := by
  let B:=QuadraticAlgebra R[X] P 0
  letI : IsDomain B:=odd_chart_domain P deg
  let f:=algebraMap R[X] B
  let t:=f (X-C u)
  let y:B:=QuadraticAlgebra.omega
  let I:Ideal B:=Ideal.span {y-f (C v)} ⊔ Ideal.span {t}
  let J:Ideal B:=Ideal.span {y+f (C v)} ⊔ Ideal.span {t}
  let emb:=FractionalIdeal.coeIdealHom (nonZeroDivisors B) (FractionRing B)
  have hIJ : I*J=Ideal.span {t} := horizontal_pair_on_model P u v hv hp
  have ht : t≠0 := by
    intro h
    have e:=congrArg QuadraticAlgebra.re h
    exact X_sub_C_ne_zero u e
  have htK : algebraMap B (FractionRing B) t≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective B (FractionRing B)).ne ht
  let tu: (FractionRing B)ˣ:=Units.mk0 _ htK
  have U:IsUnit (emb I*emb J) := by
    rw [←map_mul,hIJ]
    refine ⟨toPrincipalIdeal B (FractionRing B) tu,?_⟩
    rw [coe_toPrincipalIdeal,FractionalIdeal.coeIdealHom_apply,FractionalIdeal.coeIdeal_span_singleton]
    rfl
  exact ⟨isUnit_of_mul_isUnit_left U,isUnit_of_mul_isUnit_right U⟩

/-- On any local integral lift of the good signed chart, its closed
derivative is identically minus one, hence the preceding global principal
product applies at every integral section. -/
theorem odd_derivative_unit {R k:Type*} [CommRing R] [Field k] [CharP k 5]
    (red:R→+*k) [IsLocalHom red] (P:R[X]) (h:P.map red=X^5-X) (u:R) :
    IsUnit (P.derivative.eval u) := by
  apply (isUnit_map_iff red _).mp
  apply isUnit_iff_ne_zero.mpr
  have eq : red (P.derivative.eval u)=(P.map red).derivative.eval (red u) := by
    rw [Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  rw [eq,h]
  have h₅ : (5:k[X])=0 := CharP.cast_eq_zero _ 5
  simp [derivative_X_pow,h₅]

#print axioms odd_chart_domain
#print axioms horizontal_fractional_units
#print axioms odd_derivative_unit
end
end BealCM.FiveFibre.FormalPicard
