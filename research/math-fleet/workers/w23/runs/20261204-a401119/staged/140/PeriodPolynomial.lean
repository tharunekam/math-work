import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

noncomputable def secondPowerPoly {K:Type*} [Field K] (h:K) (d:ℕ) : K[X] :=
  taylor (1+h) (X^d)+taylor h (X^d)+taylor 1 (X^d)+X^d

theorem cubic_polarization_ring {K:Type*} [CommRing K] [CharP K 2]
    (x y z p q r:K) :
    (x+(1+p))*(y+(1+q))*(z+(1+r))+(x+p)*(y+q)*(z+r)+
      (x+1)*(y+1)*(z+1)+x*y*z =
      (q+r)*x+(p+r)*y+(p+q)*z+(p+q+r+p*q+p*r+q*r) := by
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  linear_combination (p*q*r+p*q*z+p*r*y+p*y*z+q*r*x+q*x*z+r*x*y+2*x*y*z+
    x*y+x*z+x+y*z+y+z+1)*hc

end

end MathFleet.W23.A401119
