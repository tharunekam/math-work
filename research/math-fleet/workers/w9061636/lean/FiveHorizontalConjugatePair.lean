import FiveHorizontalSections
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Ideal.Operations

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- The product of conjugate horizontal ideals is the integral principal
ideal (t).  A unit derivative gives the reverse containment even at branch
sections, with no division by a possibly zero ordinate. -/
theorem integral_conjugate_pair {R:Type*} [CommRing R] (t z w b c:R)
    (hb:IsUnit b) (eq:z*w=t*(b+t*c)) :
    (Ideal.span {z} ⊔ Ideal.span {t})*(Ideal.span {w} ⊔ Ideal.span {t})=Ideal.span {t} := by
  let I:Ideal R:=Ideal.span {z} ⊔ Ideal.span {t}
  let J:Ideal R:=Ideal.span {w} ⊔ Ideal.span {t}
  have ti:t∈I:=Submodule.mem_sup_right (Ideal.subset_span rfl)
  have tj:t∈J:=Submodule.mem_sup_right (Ideal.subset_span rfl)
  have zi:z∈I:=Submodule.mem_sup_left (Ideal.subset_span rfl)
  have wj:w∈J:=Submodule.mem_sup_left (Ideal.subset_span rfl)
  apply le_antisymm
  · rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.mul_sup]
    apply sup_le
    · apply sup_le
      · rw [Ideal.span_singleton_mul_span_singleton]
        exact (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨_,eq⟩)
      · exact Ideal.mul_le_right
    · exact sup_le Ideal.mul_le_left Ideal.mul_le_left
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h : t*b∈I*J := by
      rw [show t*b=z*w-(t*t)*c by linear_combination -eq]
      exact (I*J).sub_mem (Ideal.mul_mem_mul zi wj) ((I*J).mul_mem_right _ (Ideal.mul_mem_mul ti tj))
    obtain ⟨v,hv⟩:=hb
    have identity : t = (t*b)*(↑v⁻¹:R) := by
      rw [←hv,mul_assoc]
      simp
    simpa only [← identity] using (I*J).mul_mem_right (↑v⁻¹:R) h

/-- A section and its conjugate have an explicit inverse fractional ideal
on the integral affine double cover, provided the derivative at that
section is a unit of the base. The coefficient ring need not be a field. -/
theorem horizontal_pair_on_model {R:Type*} [CommRing R] (P:R[X]) (u v:R)
    (hv:v^2=P.eval u) (hp:IsUnit (P.derivative.eval u)) :
    let B:=QuadraticAlgebra R[X] P 0
    let f:=algebraMap R[X] B
    let t:=f (X-C u)
    let y: B:=QuadraticAlgebra.omega
    (Ideal.span {y-f (C v)} ⊔ Ideal.span {t})*(Ideal.span {y+f (C v)} ⊔ Ideal.span {t})=
      Ideal.span {t} := by
  let B:=QuadraticAlgebra R[X] P 0
  let f:=algebraMap R[X] B
  let t:=f (X-C u)
  let y:B:=QuadraticAlgebra.omega
  obtain ⟨D,hP,hD⟩:=secant_and_derivative P u
  obtain ⟨Q,hQ,_⟩:=secant_and_derivative D u
  have hsquare : y^2=f P := by
    change (QuadraticAlgebra.omega:B)^2=_
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  have hv2 : (f (C v))^2=f (C (P.eval u)) := by rw [←hv,map_pow,map_pow]
  have ed : f P-f (C (P.eval u))=t*f D := by
    simpa only [t,map_sub,map_mul] using congrArg f hP
  have eq : f D-f (C (P.derivative.eval u))=t*f Q := by
    rw [←hD]
    simpa only [t,map_sub,map_mul] using congrArg f hQ
  apply integral_conjugate_pair t _ _ _ (f Q) (hp.map (f.comp C))
  linear_combination hsquare-hv2+ed+t*eq

/-- On every local integral lift of the good odd chart, the derivative
at an integral section is a unit because it reduces to minus one. -/
theorem odd_derivative_unit {R k:Type*} [CommRing R] [Field k] [CharP k 5]
    (red:R→+*k) [IsLocalHom red] (P:R[X]) (h:P.map red=X^5-X) (u:R) :
    IsUnit (P.derivative.eval u) := by
  apply (isUnit_map_iff red _).mp
  apply isUnit_iff_ne_zero.mpr
  have eq : red (P.derivative.eval u)=(P.map red).derivative.eval (red u) := by
    rw [Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  rw [eq,h]
  have five : (5 : k) = 0 := CharP.cast_eq_zero _ 5
  have power : derivative ((X : k[X]) ^ 5) = 0 := by
    rw [derivative_X_pow]
    norm_num only [Nat.cast_ofNat]
    rw [five, C_0, zero_mul]
  have derivative : derivative ((X : k[X]) ^ 5 - X) = -1 := by
    rw [derivative_sub, power, derivative_X, zero_sub]
  rw [derivative]
  simp

#print axioms odd_derivative_unit
#print axioms integral_conjugate_pair
#print axioms horizontal_pair_on_model
end
end BealCM.FiveFibre.FormalPicard
