import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PeriodPolynomial
import FleetResearch.W23.A401119.PeriodShift
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem second_power_poly_even {K:Type*} [Field K] [CharP K 2] (h:K) (d:ℕ) :
    secondPowerPoly h (2*d)=(secondPowerPoly h d)^2 := by
  have sq (a b:K[X]) : (a+b)^2=a^2+b^2:=by
    change (a+b)^(2^1)=a^(2^1)+b^(2^1)
    rw [add_pow_char_pow]
  rw [Nat.mul_comm 2 d]
  simp only [secondPowerPoly,pow_mul,taylor_pow,sq]

theorem second_power_poly_odd_derivative {K:Type*} [Field K] [CharP K 2] (h:K) (d:ℕ) :
    derivative (secondPowerPoly h (2*d+1))=secondPowerPoly h (2*d) := by
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  have hm : derivative (X^(2*d+1):K[X])=X^(2*d) := by
    rw [derivative_X_pow]
    simp [Nat.cast_add,Nat.cast_mul,hc]
  simp only [secondPowerPoly,map_add,←taylor_derivative,hm]

end

end MathFleet.W23.A401119
