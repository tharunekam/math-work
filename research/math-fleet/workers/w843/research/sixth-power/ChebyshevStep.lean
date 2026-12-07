import Mathlib

namespace Fleet687.ChebyshevStep

/-- Prime-power exponents in the five-factor Chebyshev factorial ratio. -/
def staircase (n : ℕ) : ℤ :=
  (n:ℤ) - ((n/2:ℕ):ℤ) - ((n/3:ℕ):ℤ) - ((n/5:ℕ):ℤ) + ((n/30:ℕ):ℤ)

theorem staircase_period (n : ℕ) : staircase (n+30) = staircase n := by
  simp only [staircase,show (n+30)/2=n/2+15 by omega,
    show (n+30)/3=n/3+10 by omega,show (n+30)/5=n/5+6 by omega,
    show (n+30)/30=n/30+1 by omega,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

theorem staircase_mod (n : ℕ) : staircase n = staircase (n%30) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<30
    · rw [Nat.mod_eq_of_lt small]
    · calc
        _ = staircase ((n-30)+30) := congrArg staircase (by omega)
        _ = staircase (n-30) := staircase_period _
        _ = staircase ((n-30)%30) := ih _ (by omega)
        _ = _ := congrArg staircase (by omega)

theorem staircase_zero_or_one (n : ℕ) : staircase n=0 ∨ staircase n=1 := by
  have table : ∀ r : Fin 30, staircase r.val=0 ∨ staircase r.val=1 := by decide
  rw [staircase_mod n]
  exact table ⟨n%30,Nat.mod_lt _ (by decide)⟩

theorem staircase_first_five {n : ℕ} (positive : 1 ≤ n) (small : n < 6) : staircase n=1 := by
  interval_cases n <;> decide

/-- Rounding the endpoint to the next multiple of thirty is harmless in the recursion. -/
theorem recurrence_arithmetic {n m : ℕ} (bound : 6100 ≤ n) (close : 30*m ≤ n+29) :
    29*(m:ℝ)+(7/6)*(5*m) ≤ (7/6)*n := by
  have h := (show 30*(m:ℝ) ≤ n+29 by exact_mod_cast close)
  have hn := (show (6100:ℝ) ≤ n by exact_mod_cast bound)
  linarith only [h,hn]

/-- A local multiplicative Chebyshev constant, verified with rational comparisons. -/
theorem factorial_log_constant : 19*Real.log 2 + 14*Real.log 3 ≤ 29 := by
  have cmp : (3:ℝ) ≤ (33/32)^36 := by norm_num
  have logarithm := Real.log_le_log (by norm_num : 0<(3:ℝ)) cmp
  rw [Real.log_pow] at logarithm
  have point := Real.log_le_sub_one_of_pos (by norm_num : 0<(33:ℝ)/32)
  linarith only [logarithm,point,Real.log_two_lt_d9]

end Fleet687.ChebyshevStep

#print axioms Fleet687.ChebyshevStep.staircase_period
#print axioms Fleet687.ChebyshevStep.staircase_mod
#print axioms Fleet687.ChebyshevStep.staircase_zero_or_one
#print axioms Fleet687.ChebyshevStep.staircase_first_five
#print axioms Fleet687.ChebyshevStep.recurrence_arithmetic
#print axioms Fleet687.ChebyshevStep.factorial_log_constant
