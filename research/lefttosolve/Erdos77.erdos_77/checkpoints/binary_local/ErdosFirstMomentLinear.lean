import ErdosFirstMomentFinite
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.Linarith

namespace Erdos77FirstMoment

open Filter

/-- The Taylor term of exp(k) and exp(1)<4 give an entirely explicit
factorial bound. The counting argument below is the classical 1947 Erdős bound. -/
theorem factorial_controls_power (k : ℕ) : k^k≤4^k*k.factorial := by
  have fpos:(0:ℝ)<k.factorial:=by exact_mod_cast Nat.factorial_pos k
  have term:((k:ℝ)^k)/(k.factorial:ℝ)≤Real.exp (k:ℝ) :=
    Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k
  have exp_le:Real.exp (k:ℝ)≤(4:ℝ)^k := by
    calc
      Real.exp (k:ℝ)=(Real.exp 1)^k := by simpa only [mul_one] using Real.exp_nat_mul 1 k
      _ ≤(4:ℝ)^k := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) k
  have target:= (div_le_iff₀ fpos).mp (term.trans exp_le)
  exact_mod_cast target

/-- An explicit linear prefactor in front of the classical exponential
lower bound. Floors are avoided by stating the scale as 2t+6≤k. -/
theorem linear_times_power_lt_ramsey (t k : ℕ) (hk:2*t+6≤k) :
    k*2^t<SimpleGraph.diagonalRamsey k := by
  apply classical_first_moment (k*2^t) k (by omega)
  let N:=k*2^t
  have count:N.choose k≤2^((t+2)*k) := by
    apply Nat.le_of_mul_le_mul_left (c:=k.factorial) _ (Nat.factorial_pos k)
    calc
      k.factorial*N.choose k≤N^k := by
        rw [←Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow _ _
      _ = k^k*2^(t*k) := by rw [Nat.pow_mul];exact Nat.mul_pow _ _ _
      _ ≤ (4^k*k.factorial)*2^(t*k) := Nat.mul_le_mul_right _ (factorial_controls_power k)
      _ = k.factorial*2^((t+2)*k) := by
        rw [Nat.add_mul,Nat.pow_add,Nat.pow_mul (2:ℕ) 2 k]
        ring
  have h0:2*(t+2)+1≤k-1:=by omega
  have h1:=Nat.mul_le_mul_right k h0
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm (k-1) k] at h1
  have exponent:(t+2)*k+1<k.choose 2:=by rw [Nat.choose_two_right];omega
  calc
    2*(k*2^t).choose k≤2*2^((t+2)*k) := Nat.mul_le_mul_left 2 count
    _ = 2^((t+2)*k+1) := by rw [Nat.pow_succ,Nat.mul_comm]
    _ < 2^(k.choose 2) := Nat.pow_lt_pow_right (by decide) exponent

theorem ratio_ge_linear {k : ℕ} (hk : 6≤k) :
    (k:ℝ)/16 < (SimpleGraph.diagonalRamsey k:ℝ)/(Real.sqrt 2)^k := by
  let t:=(k-6)/2
  have scale:2*t+6≤k:=by dsimp [t];omega
  have tail:k≤2*(t+4):=by dsimp [t];omega
  have lower:(k:ℝ)*(2:ℝ)^t<(SimpleGraph.diagonalRamsey k:ℝ):=by
    exact_mod_cast linear_times_power_lt_ramsey t k scale
  have upper : (Real.sqrt 2)^k≤(2:ℝ)^t*16 := by
    calc
      (Real.sqrt 2)^k≤(Real.sqrt 2)^(2*(t+4)) :=
        pow_le_pow_right₀ (by exact (Real.one_le_sqrt.mpr (by norm_num))) tail
      _ = (2:ℝ)^t*16 := by rw [pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),pow_add];norm_num
  apply (lt_div_iff₀ (by positivity)).2
  calc
    ((k:ℝ)/16)*(Real.sqrt 2)^k≤((k:ℝ)/16)*((2:ℝ)^t*16) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = (k:ℝ)*2^t := by ring
    _ < (SimpleGraph.diagonalRamsey k:ℝ) := lower

/-- In particular the exact diagonal Ramsey number divided by
the bare sqrt(2)^k exponential tends to positive infinity. -/
theorem ratio_tendsto_atTop :
    Tendsto (fun k : ℕ => (SimpleGraph.diagonalRamsey k:ℝ)/(Real.sqrt 2)^k) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  obtain ⟨N,hN⟩:=exists_nat_gt (16*x)
  filter_upwards [eventually_ge_atTop (max 6 N)] with n hn
  have h6:6≤n:=le_trans (le_max_left _ _) hn
  have hnN:(N:ℝ)≤n:=by exact_mod_cast (le_trans (le_max_right _ _) hn)
  linarith [ratio_ge_linear h6]

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.factorial_controls_power
#print axioms Erdos77FirstMoment.linear_times_power_lt_ramsey
#print axioms Erdos77FirstMoment.ratio_ge_linear
#print axioms Erdos77FirstMoment.ratio_tendsto_atTop
