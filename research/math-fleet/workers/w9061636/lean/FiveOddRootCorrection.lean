import FiveCoordinateRing
import Mathlib.Algebra.Polynomial.Degree.Operations

open Polynomial
namespace BealCM.FiveFibre.FormalPicard
noncomputable section

/-- On the actual geometric special fibre, a first-order root correction
cannot acquire an extra pole at infinity. Multiplicativity of the norm
gives the needed cancellation of the full variable exponent. -/
theorem bounded_root_correction {k:Type*} [Field k] (base:k) (z h q:CurveRing base)
    (hz:z≠0) (hh:h≠0) (n:ℕ)
    (bound:(QuadraticAlgebra.norm (z*h^n*q)).natDegree≤
      (n+1)*(QuadraticAlgebra.norm h).natDegree) :
    (QuadraticAlgebra.norm q).natDegree≤(QuadraticAlgebra.norm h).natDegree := by
  by_cases hq:q=0
  · simp [hq]
  have nz:QuadraticAlgebra.norm z≠0:=fun e=>hz (norm_zero_point base z e)
  have nh:QuadraticAlgebra.norm h≠0:=fun e=>hh (norm_zero_point base h e)
  have nq:QuadraticAlgebra.norm q≠0:=fun e=>hq (norm_zero_point base q e)
  rw [map_mul,map_mul,map_pow,natDegree_mul (mul_ne_zero nz (pow_ne_zero _ nh)) nq,
    natDegree_mul nz (pow_ne_zero _ nh),natDegree_pow,Nat.add_mul,one_mul] at bound
  omega

#print axioms bounded_root_correction
end
end BealCM.FiveFibre.FormalPicard
