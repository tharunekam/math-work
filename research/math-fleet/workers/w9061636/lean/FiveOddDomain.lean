import FiveDoubleCoverBase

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
  have : NoZeroDivisors B := {
    eq_zero_or_eq_zero_of_mul_eq_zero := by
      intro a b h
      have e:=congrArg QuadraticAlgebra.norm h
      rw [map_mul,QuadraticAlgebra.norm_zero] at e
      exact (mul_eq_zero.mp e).imp (nz a) (nz b) }
  exact NoZeroDivisors.to_isDomain B

#print axioms odd_chart_domain
end
end BealCM.FiveFibre.FormalPicard
