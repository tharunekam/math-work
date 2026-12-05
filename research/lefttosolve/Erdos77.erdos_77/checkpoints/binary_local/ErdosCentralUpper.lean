import ErdosRamseyModel
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Model

open Filter
open scoped Topology

/-- The factor 3k+1 follows from the exact recurrence for the central
binomial coefficient. The polynomial slack in the induction is 4k. -/
theorem central_square_upper (k : ℕ) : (3*k+1)*k.centralBinom^2≤16^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_left (c:=(k+1)^2) _ (by positivity)
    have step : (3*(k+1)+1)*(2*(2*k+1))^2≤16*((k+1)^2*(3*k+1)) := by nlinarith
    calc
      (k+1)^2*((3*(k+1)+1)*(k+1).centralBinom^2) =
          (3*(k+1)+1)*((k+1)*(k+1).centralBinom)^2 := by ring
      _ = ((3*(k+1)+1)*(2*(2*k+1))^2)*k.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ];ring
      _ ≤ (16*((k+1)^2*(3*k+1)))*k.centralBinom^2 := Nat.mul_le_mul_right _ step
      _ = (k+1)^2*(16*((3*k+1)*k.centralBinom^2)) := by ring
      _ ≤ (k+1)^2*(16*16^k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = (k+1)^2*16^(k+1) := by rw [Nat.pow_succ 16 k,Nat.mul_comm 16]

/-- The literal canonical Ramsey number has the classical
square-root loss relative to 4^k, with an explicit square certificate. -/
theorem native_square_upper (k : ℕ) :
    (3*k+1)*(SimpleGraph.diagonalRamsey k)^2≤16^k := by
  have cap : SimpleGraph.diagonalRamsey k≤k.centralBinom := by
    simpa only [Nat.centralBinom,Nat.two_mul] using native_central_upper k
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)).trans (central_square_upper k)

/-- The exact normalized sequence R(k,k)/4^k tends to zero. -/
theorem ratio_four_tendsto_zero :
    Tendsto (fun k : ℕ=>(SimpleGraph.diagonalRamsey k:ℝ)/(4:ℝ)^k) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε ep
  obtain ⟨N,hN⟩:=exists_nat_gt (1/ε^2)
  refine ⟨N,?_⟩
  intro k hk
  let r:ℝ:=(SimpleGraph.diagonalRamsey k:ℝ)/(4:ℝ)^k
  have r0 : 0≤r := by dsimp [r];positivity
  have square : (3*(k:ℝ)+1)*r^2≤1 := by
    dsimp only [r]
    rw [div_pow,←mul_div_assoc]
    apply (div_le_one (by positivity)).mpr
    calc
      (3*(k:ℝ)+1)*(SimpleGraph.diagonalRamsey k:ℝ)^2≤(16:ℝ)^k := by exact_mod_cast native_square_upper k
      _ = ((4:ℝ)^2)^k := by norm_num
      _ = ((4:ℝ)^k)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 k]
  have cast : (N:ℝ)≤k:=by exact_mod_cast hk
  have big : 1<(3*(k:ℝ)+1)*ε^2 := by
    have z : 1<(N:ℝ)*ε^2 := (div_lt_iff₀ (by positivity)).mp hN
    exact z.trans_le (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg k]) (sq_nonneg ε))
  have small : r<ε := by
    by_contra! large
    have bound:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le large 2) (by positivity : 0≤3*(k:ℝ)+1)
    linarith
  change dist r 0<ε
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg r0] using small

end Erdos77Model

#print axioms Erdos77Model.central_square_upper
#print axioms Erdos77Model.native_square_upper
#print axioms Erdos77Model.ratio_four_tendsto_zero
