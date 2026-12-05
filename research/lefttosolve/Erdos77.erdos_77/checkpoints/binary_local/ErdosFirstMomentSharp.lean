import ErdosFirstMomentFinite
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! The asymptotic linear prefactor afforded by Erdős's classical 1947
first-moment argument, expressed with the canonical diagonal Ramsey
number of FormalConjectures. -/

namespace Erdos77FirstMoment

open Filter
open scoped Topology

private theorem pair_and_diagonal (k : ℕ) : k+2*k.choose 2=k*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change k+1+2*((k+1).choose 2)=(k+1)*(k+1)
    have step : (k+1).choose 2=k+k.choose 2:=by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ k 1
    rw [step]
    nlinarith only [ih]

theorem exp_factorial_power (k : ℕ) : (k:ℝ)^k≤(Real.exp 1)^k*(k.factorial:ℝ) := by
  have a:=Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k
  have b := (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℝ)<k.factorial)).mp a
  simpa only [show Real.exp (k:ℝ)=(Real.exp 1)^k by simpa only [mul_one] using Real.exp_nat_mul 1 k] using b

theorem sqrt_two_square_index (k : ℕ) :
    ((Real.sqrt 2)^k)^k=(Real.sqrt 2)^k*2^(k.choose 2) := by
  let q:=Real.sqrt 2
  calc
    (q^k)^k=q^(k*k) := (pow_mul _ _ _).symm
    _ = q^(k+2*k.choose 2) := congrArg (fun j : ℕ => q^j) (pair_and_diagonal k).symm
    _ = q^k*(q^2)^(k.choose 2) := by rw [pow_add,pow_mul]
    _ = q^k*2^(k.choose 2) := by rw [show q^2=2 from Real.sq_sqrt (by norm_num)]

/-- Failure of the first-moment test at the exact Ramsey threshold,
with the falling factorial bounded by the ordinary kth power. -/
theorem factorial_entropy (k : ℕ) (hk : 2≤k) :
    k.factorial*2^(k.choose 2)≤2*(SimpleGraph.diagonalRamsey k)^k := by
  let R:=SimpleGraph.diagonalRamsey k
  have fail : 2^(k.choose 2)≤2*R.choose k := by
    by_contra! cannot
    exact (Nat.lt_irrefl R) (classical_first_moment R k hk cannot)
  calc
    k.factorial*2^(k.choose 2)≤k.factorial*(2*R.choose k) := Nat.mul_le_mul_left _ fail
    _ = 2*(R.descFactorial k) := by rw [Nat.descFactorial_eq_factorial_mul_choose];ring
    _ ≤ 2*R^k := Nat.mul_le_mul_left 2 (Nat.descFactorial_le_pow _ _)

/-- At the exact finite threshold the dimensionless ratio has kth
power at least one half. This retains the exact Euler and square-root
factors from the factorial estimate. -/
theorem erdos_power_prefactor (k : ℕ) (hk : 2≤k) :
    ((k:ℝ)*(Real.sqrt 2)^k)^k≤2*((SimpleGraph.diagonalRamsey k:ℝ)*Real.exp 1*Real.sqrt 2)^k := by
  let R:ℝ:=SimpleGraph.diagonalRamsey k
  let q:=Real.sqrt 2
  have q0 : 0<q := by dsimp [q];positivity
  have factorial:=exp_factorial_power k
  have count : (k.factorial:ℝ)*(2:ℝ)^(k.choose 2)≤2*R^k := by
    dsimp only [R]
    exact_mod_cast factorial_entropy k hk
  have combined : (2:ℝ)^(k.choose 2)*(k:ℝ)^k≤2*((Real.exp 1)*R)^k :=
    calc
      (2:ℝ)^(k.choose 2)*(k:ℝ)^k≤2^(k.choose 2)*((Real.exp 1)^k*k.factorial) :=
        mul_le_mul_of_nonneg_left factorial (by positivity)
      _ = (Real.exp 1)^k*((k.factorial:ℝ)*2^(k.choose 2)) := by ring
      _ ≤ (Real.exp 1)^k*(2*R^k) := mul_le_mul_of_nonneg_left count (by positivity)
      _ = 2*(Real.exp 1*R)^k := by rw [mul_pow];ring
  have pp : (q^k)^k=q^k*2^(k.choose 2) := sqrt_two_square_index k
  calc
    ((k:ℝ)*q^k)^k = q^k*(2^(k.choose 2)*(k:ℝ)^k) := by rw [mul_pow,pp];ring
    _ ≤ q^k*(2*(Real.exp 1*R)^k) := mul_le_mul_of_nonneg_left combined (by positivity)
    _ = 2*(R*Real.exp 1*q)^k := by simp only [mul_pow];ring

/-- Every factor c strictly between 0 and 1 is eventually attained in
the usual Erdős lower estimate R(k) ≥ (c/(e sqrt 2)) k (sqrt 2)^k. -/
theorem erdos_eventual_prefactor (c : ℝ) (positive : 0<c) (small : c<1) :
    ∀ᶠ k : ℕ in atTop,
      c*((k:ℝ)*(Real.sqrt 2)^k)≤(SimpleGraph.diagonalRamsey k:ℝ)*Real.exp 1*Real.sqrt 2 := by
  have cv : Tendsto (fun k : ℕ => c^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one positive.le small
  have half : ∀ᶠ k : ℕ in atTop,c^k<(1:ℝ)/2 :=
    cv.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [half,eventually_ge_atTop 2] with k hk large
  let R : ℝ:=SimpleGraph.diagonalRamsey k
  let q:=Real.sqrt 2
  let L:ℝ:=(k:ℝ)*q^k
  have q0:0<q:=by dsimp [q];positivity
  have k0:(0:ℝ)<k:=by exact_mod_cast (show 0<k by omega)
  have L0:0<L:=mul_pos k0 (pow_pos q0 _)
  have R0 : 0≤R:=Nat.cast_nonneg _
  by_contra! bad
  have le : (R*Real.exp 1*q)^k≤(c*L)^k :=
    pow_le_pow_left₀ (by positivity) bad.le k
  have wrong : 2*(R*Real.exp 1*q)^k<L^k := calc
    2*(R*Real.exp 1*q)^k≤2*(c*L)^k := mul_le_mul_of_nonneg_left le (by norm_num)
    _ = (2*c^k)*L^k := by rw [mul_pow];ring
    _ < 1*L^k := mul_lt_mul_of_pos_right (by linarith) (pow_pos L0 _)
    _ = L^k := one_mul _
  exact (not_lt_of_ge (erdos_power_prefactor k large)) wrong

end Erdos77FirstMoment

#print axioms Erdos77FirstMoment.exp_factorial_power
#print axioms Erdos77FirstMoment.sqrt_two_square_index
#print axioms Erdos77FirstMoment.factorial_entropy
#print axioms Erdos77FirstMoment.erdos_power_prefactor
#print axioms Erdos77FirstMoment.erdos_eventual_prefactor
