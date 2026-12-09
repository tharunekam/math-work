import FiveOddDomain
import FiveHorizontalConjugatePair
import FiveRegisteredOddChart
import Mathlib.RingTheory.ClassGroup.Basic

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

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
  rw [eq,h,(IntegralTower.reduced_derivatives (k:=k)).1]
  simp

#print axioms horizontal_fractional_units
#print axioms odd_derivative_unit
end
end BealCM.FiveFibre.FormalPicard
