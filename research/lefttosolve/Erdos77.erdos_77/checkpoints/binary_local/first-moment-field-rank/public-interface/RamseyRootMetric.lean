module
public import RamseySlopeMetric
public import RamseyHeightFactor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace Erdos77RankCost

open Filter

private theorem log_height_window (n : ℕ) (pos : 0<n) :
    0≤(height n:ℝ)*Real.log 2-Real.log n ∧
      (height n:ℝ)*Real.log 2-Real.log n≤Real.log 2 := by
  have bounds:=dyadic_factor_window n pos
  have realpos : 0<(n:ℝ) := by exact_mod_cast pos
  have lower : (n:ℝ)≤(2:ℝ)^height n := by exact_mod_cast bounds.1
  have upper : (2:ℝ)^height n≤2*(n:ℝ) := by exact_mod_cast bounds.2.le
  have lo:=Real.log_le_log realpos lower
  have hi:=Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) upper
  rw [Real.log_pow] at lo
  rw [Real.log_pow,Real.log_mul (by norm_num : (2:ℝ)≠0) realpos.ne'] at hi
  exact ⟨by linarith only [lo], by linarith only [hi]⟩

/-- For any eventually positive integer orders, normalized dyadic height
is Cauchy exactly when the ordinary real kth roots have a limit. -/
theorem height_cauchy_iff_root_converges (N : ℕ→ℕ) (positive : ∀ k,0<k → 0<N k) :
    RatioCauchy (fun k => height (N k)) ↔ ∃ L : ℝ,
      Tendsto (fun k : ℕ => (N k:ℝ)^(1/(k:ℝ))) atTop (nhds L) := by
  let a (k : ℕ) : ℝ := (height (N k):ℝ)/k
  let b (k : ℕ) : ℝ := Real.log (N k)/k
  let d (k : ℕ) : ℝ := a k*Real.log 2-b k
  let root (k : ℕ) : ℝ := (N k:ℝ)^(1/(k:ℝ))
  have positive_log : 0<Real.log 2 := Real.log_pos (by norm_num)
  have small : Tendsto d atTop (nhds 0) := by
    have bound : Tendsto (fun k : ℕ => Real.log 2/(k:ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have w:= (log_height_window (N k) (positive k hk)).1
      dsimp only [d,a,b]
      rw [div_mul_eq_mul_div,←sub_div]
      exact div_nonneg w (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have w:= (log_height_window (N k) (positive k hk)).2
      dsimp only [d,a,b]
      rw [div_mul_eq_mul_div,←sub_div]
      exact div_le_div_of_nonneg_right w (Nat.cast_nonneg _)
  have root_exp : root =ᶠ[atTop] (fun k => Real.exp (b k)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have pos : (0:ℝ)<N k := by exact_mod_cast positive k hk
    dsimp only [root,b]
    rw [Real.rpow_def_of_pos pos,div_eq_mul_inv,one_mul,div_eq_mul_inv]
  have root_ge : ∀ᶠ k in atTop, 1≤root k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have one : (1:ℝ)≤N k := by exact_mod_cast positive k hk
    exact Real.one_le_rpow one (div_nonneg zero_le_one (Nat.cast_nonneg _))
  rw [ratio_cauchy_iff_converges]
  change (∃ A : ℝ,Tendsto a atTop (nhds A)) ↔ ∃ L : ℝ,Tendsto root atTop (nhds L)
  constructor
  · rintro ⟨A,hA⟩
    have blog : Tendsto b atTop (nhds (A*Real.log 2)) := by
      have h := (hA.mul_const (Real.log 2)).sub small
      have val (k : ℕ) : a k*Real.log 2-d k=b k := by dsimp only [d]; ring
      simpa only [sub_zero,val] using h
    exact ⟨_,(Real.continuous_exp.continuousAt.tendsto.comp blog).congr' root_exp.symm⟩
  · rintro ⟨L,hL⟩
    have nonzero : L≠0 := by
      have one : 1≤L := ge_of_tendsto hL root_ge
      linarith
    have blog : Tendsto b atTop (nhds (Real.log L)) := by
      apply ((Real.continuousAt_log nonzero).tendsto.comp hL).congr'
      filter_upwards [root_exp] with k h
      change Real.log (root k)=b k
      rw [h,Real.log_exp]
    have h := blog.add small
    have mul : Tendsto (fun k => a k*Real.log 2) atTop (nhds (Real.log L)) := by
      have val (k : ℕ) : b k+d k=a k*Real.log 2 := by dsimp only [d]; ring
      simpa only [add_zero,val] using h
    refine ⟨Real.log L/Real.log 2,?_⟩
    simpa only [mul_div_cancel_right₀ _ positive_log.ne'] using mul.div_const (Real.log 2)

end Erdos77RankCost

#print axioms Erdos77RankCost.height_cauchy_iff_root_converges
