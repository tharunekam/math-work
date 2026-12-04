import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PeriodPolynomial
import FleetResearch.W23.A401119.PeriodShift
import FleetResearch.W23.A401119.PeriodCubic
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem second_power_poly_shift {K:Type*} [Field K] [CharP K 2] {h:K} {d:ℕ}
    (hh:secondPowerPoly h d=0) : secondPowerPoly h (d/2)=0 := by
  rcases Nat.mod_two_eq_zero_or_one d with he|ho
  · rw [show d=2*(d/2) by omega,second_power_poly_even] at hh
    exact eq_zero_of_pow_eq_zero hh
  · have H:=congrArg derivative hh
    rw [show d=2*(d/2)+1 by omega,second_power_poly_odd_derivative,second_power_poly_even,map_zero] at H
    exact eq_zero_of_pow_eq_zero H

theorem second_power_poly_shifts {K:Type*} [Field K] [CharP K 2] {h:K} {d:ℕ}
    (hh:secondPowerPoly h d=0) (s:ℕ) : secondPowerPoly h (d/2^s)=0 := by
  induction s with
  | zero => simpa only [pow_zero,Nat.div_one] using hh
  | succ s ih => rw [pow_succ,←Nat.div_div_eq_div_mul];exact second_power_poly_shift ih

theorem monomial_period_rigid_of_cubic_prefix {K:Type*} [Field K] [CharP K 2] [Fintype K]
    {d s a b:ℕ} {h:K} (hd:d< Fintype.card K) (ha:0< a) (hab:a< b)
    (bits:d/2^s=1+2^a+2^b) (hh:∀ x:K,(x+(1+h))^d+(x+h)^d+(x+1)^d+x^d=0) :
    h=0 ∨ h=1 := by
  have H:=second_power_poly_shifts (second_power_period_polynomial hd hh) s
  rw [bits] at H
  exact cubic_power_period_rigid ha hab H

end

end MathFleet.W23.A401119
