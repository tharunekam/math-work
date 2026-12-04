import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SignedPowerChart
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem pair_power_chart_identity {K:Type*} [Field K] [CharP K 2] (x y:K) :
    ∀ j, x^j+y^j=pairPowerChart (x+y) (x*y) j
  | 0 => by simp [pairPowerChart,CharTwo.add_self_eq_zero]
  | 1 => by simp [pairPowerChart]
  | j+2 => by
    rw [pairPowerChart,←pair_power_chart_identity x y (j+1),←pair_power_chart_identity x y j]
    have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
    simp only [pow_succ]
    linear_combination -(x^j*x*y+y^j*y*x)*hc

theorem pair_power_positive_chart {K:Type*} [Field K] [CharP K 2] (x:K) (e:ℕ) :
    (x+1)^e+x^e=pairPowerChart 1 (x*(x+1)) e := by
  have h : (x+1)+x=1:=by rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [pair_power_chart_identity,h,mul_comm (x+1) x]

end

end MathFleet.W23.A401119
