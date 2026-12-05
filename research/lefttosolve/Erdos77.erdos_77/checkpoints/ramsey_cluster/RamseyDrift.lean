import Support
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos77RamseyDrift

open Filter
open Erdos77Bounds

/-- Monotonicity for the exact pinned diagonal Ramsey number. -/
theorem diagonalRamsey_monotone : Monotone SimpleGraph.diagonalRamsey := by
  intro m n hmn
  by_contra! h
  obtain ⟨G, hG, hC⟩ := exists_ramseyFree_of_lt (k := m) (l := m) h
  exact diagonalRamsey_property_of_card n (by simp) G
    ⟨SimpleGraph.CliqueFree.mono hmn hG, SimpleGraph.CliqueFree.mono hmn hC⟩

noncomputable def normalizedLog (n : ℕ) : ℝ :=
  Real.log (SimpleGraph.diagonalRamsey n : ℝ) / (n : ℝ)

/-- The exact root expression occurring in Erdős 77. -/
noncomputable def normalizedRoot (n : ℕ) : ℝ :=
  (SimpleGraph.diagonalRamsey n : ℝ) ^ (1 / (n : ℝ))

private theorem ramsey_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < SimpleGraph.diagonalRamsey n := by
  exact_mod_cast hn.trans_le (le_diagonalRamsey n)

theorem normalizedLog_nonneg (n : ℕ) : 0 ≤ normalizedLog n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [normalizedLog]
  have h : 1 ≤ SimpleGraph.diagonalRamsey n := (Nat.succ_le_of_lt hn).trans (le_diagonalRamsey n)
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast h)) (Nat.cast_nonneg _)

theorem normalizedLog_le_log_four (n : ℕ) : normalizedLog n ≤ Real.log 4 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simpa only [normalizedLog, Nat.cast_zero, div_zero] using
      Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hpow : (SimpleGraph.diagonalRamsey n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast diagonalRamsey_le_four_pow n
  apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2
  simpa only [Real.log_pow, mul_comm] using Real.log_le_log (ramsey_pos hn) hpow

/-- At each positive index, the downward increment of log(R(n))/n is
at most log(4)/(n+1). -/
theorem log_drop_le (n : ℕ) (hn : 0 < n) :
    normalizedLog n - normalizedLog (n + 1) ≤ Real.log 4 / ((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmono : (SimpleGraph.diagonalRamsey n : ℝ) ≤ SimpleGraph.diagonalRamsey (n + 1) := by
    exact_mod_cast diagonalRamsey_monotone (Nat.le_succ n)
  have hlog := Real.log_le_log (ramsey_pos hn) hmono
  have hnMul : normalizedLog n * (n : ℝ) = Real.log (SimpleGraph.diagonalRamsey n : ℝ) :=
    div_mul_cancel₀ _ hn'.ne'
  have hsMul : normalizedLog (n + 1) * ((n : ℝ) + 1) =
      Real.log (SimpleGraph.diagonalRamsey (n + 1) : ℝ) := by
    unfold normalizedLog
    rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ hs.ne']
  apply (le_div_iff₀ hs).2
  rw [sub_mul, hsMul, mul_add, mul_one, hnMul]
  linarith only [hlog, normalizedLog_le_log_four n]

private theorem eventually_small_of_rate (d : ℕ → ℝ) (C : ℝ)
    (h : ∀ n : ℕ, 0 < n → d n ≤ C / ((n : ℝ) + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, d n < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C / ε)
  filter_upwards [eventually_ge_atTop (K + 1)] with n hn
  have hKn : (K : ℝ) < (n : ℝ) + 1 := by
    exact_mod_cast (show K < n + 1 by omega)
  apply (h n (by omega)).trans_lt
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
  simpa only [mul_comm] using (div_lt_iff₀ hε).1 (hK.trans hKn)

theorem eventually_small_log_drop (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normalizedLog n - normalizedLog (n + 1) < ε :=
  eventually_small_of_rate _ _ log_drop_le ε hε

theorem normalizedRoot_eq_exp (n : ℕ) : normalizedRoot n = Real.exp (normalizedLog n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [normalizedLog, normalizedRoot]
  rw [normalizedRoot, Real.rpow_def_of_pos (ramsey_pos hn), normalizedLog, one_div, div_eq_mul_inv]

theorem normalizedRoot_mem_Icc (n : ℕ) : normalizedRoot n ∈ Set.Icc (1 : ℝ) 4 := by
  rw [normalizedRoot_eq_exp]
  constructor
  · simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (normalizedLog_nonneg n)
  · simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using
      Real.exp_le_exp.mpr (normalizedLog_le_log_four n)

/-- The original Ramsey root has downward increment at most 4 log(4)/(n+1).
The exponential tangent inequality suffices on the bounded log interval. -/
theorem root_drop_le (n : ℕ) (hn : 0 < n) :
    normalizedRoot n - normalizedRoot (n + 1) ≤ (4 * Real.log 4) / ((n : ℝ) + 1) := by
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hExp : Real.exp (normalizedLog n) ≤ 4 := by
    rw [← normalizedRoot_eq_exp]
    exact (normalizedRoot_mem_Icc n).2
  rw [normalizedRoot_eq_exp, normalizedRoot_eq_exp]
  by_cases hle : normalizedLog n ≤ normalizedLog (n + 1)
  · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr hle)).trans
      (div_nonneg (mul_nonneg (by norm_num) hlog4) (by positivity))
  have hnn : 0 ≤ normalizedLog n - normalizedLog (n + 1) := sub_nonneg.mpr (le_of_not_ge hle)
  have ht := Real.add_one_le_exp (normalizedLog (n + 1) - normalizedLog n)
  rw [Real.exp_sub] at ht
  have hprod := (le_div_iff₀ (Real.exp_pos _)).mp ht
  calc
    _ ≤ (normalizedLog n - normalizedLog (n + 1)) * Real.exp (normalizedLog n) := by
      nlinarith only [hprod]
    _ ≤ (normalizedLog n - normalizedLog (n + 1)) * 4 := mul_le_mul_of_nonneg_left hExp hnn
    _ ≤ (Real.log 4 / ((n : ℝ) + 1)) * 4 := mul_le_mul_of_nonneg_right (log_drop_le n hn) (by norm_num)
    _ = _ := by ring

theorem eventually_small_root_drop (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normalizedRoot n - normalizedRoot (n + 1) < ε :=
  eventually_small_of_rate _ _ root_drop_le ε hε

end Erdos77RamseyDrift

#print axioms Erdos77RamseyDrift.diagonalRamsey_monotone
#print axioms Erdos77RamseyDrift.normalizedLog_nonneg
#print axioms Erdos77RamseyDrift.normalizedLog_le_log_four
#print axioms Erdos77RamseyDrift.log_drop_le
#print axioms Erdos77RamseyDrift.eventually_small_log_drop
#print axioms Erdos77RamseyDrift.normalizedRoot_eq_exp
#print axioms Erdos77RamseyDrift.normalizedRoot_mem_Icc
#print axioms Erdos77RamseyDrift.root_drop_le
#print axioms Erdos77RamseyDrift.eventually_small_root_drop
