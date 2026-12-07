module
prelude
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Erdos41.CountCubicTendsto
open Filter
open scoped Topology

/-- Eventual strict integer cubic counting bounds give ordinary convergence
of the exact real ratio, even when the counting profile is not monotone. -/
theorem zero (c : ℕ → ℕ) (bounds : ∀P : ℕ, ∃b : ℕ,∀N,b≤N → P*(c N)^3<N) :
    Tendsto (fun N : ℕ => (c N:ℝ)/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hp
  obtain ⟨p,hp'⟩ := exists_nat_gt (1/ε)
  have rp : (0:ℝ)<p := lt_trans (one_div_pos.mpr hp) hp'
  have inv : (1:ℝ)/p<ε := (div_lt_iff₀ rp).mpr (by
    have := (div_lt_iff₀ hp).mp hp'
    simpa only [mul_comm] using this)
  obtain ⟨b,late⟩ := bounds (p^3)
  refine ⟨max b 1,?_⟩
  intro N hN
  have ni : 0<N := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right _ _) hN)
  have nr : (0:ℝ)<N := by exact_mod_cast ni
  have den := Real.rpow_pos_of_pos nr (1/3:ℝ)
  have bound := late N (Nat.le_trans (Nat.le_max_left _ _) hN)
  have cubic : (p*c N)^3≤N := by rw [Nat.mul_pow]; exact bound.le
  have rr : ((p:ℝ)*(c N:ℝ))^3≤(N:ℝ) := by exact_mod_cast cubic
  have root := Real.rpow_le_rpow (pow_nonneg (mul_nonneg rp.le (Nat.cast_nonneg _)) _) rr
    (by norm_num : (0:ℝ)≤1/3)
  have eq : (((p:ℝ)*(c N:ℝ))^3)^(1/3:ℝ)=(p:ℝ)*(c N:ℝ) := by
    simpa only [one_div, Nat.cast_ofNat] using Real.pow_rpow_inv_natCast (n:=3) (x:=(p:ℝ)*(c N:ℝ))
      (mul_nonneg rp.le (Nat.cast_nonneg _)) (by decide)
  rw [eq] at root
  have ratio : (c N:ℝ)/(N:ℝ)^(1/3:ℝ)≤(1:ℝ)/p :=
    (div_le_div_iff₀ den rp).mpr (by simpa only [one_mul,mul_comm] using root)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) den.le)] using ratio.trans_lt inv

end Erdos41.CountCubicTendsto
#print axioms Erdos41.CountCubicTendsto.zero
