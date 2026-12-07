import AbelShell

/-! Abel summation on the actual, possibly shortened, outermost interval. -/

namespace Fleet687.Bonferroni

open Finset Real

private theorem upper_log_twenty_thirteenths :
    Real.log ((20:ℝ)/13) ≤ 7/16 := by
  have bound : (20:ℝ)/13 ≤ (263/256)^16 := by norm_num
  have compare := Real.log_le_log (by norm_num : 0 < (20:ℝ)/13) bound
  rw [Real.log_pow] at compare
  have elementary := Real.log_le_sub_one_of_pos (by norm_num : 0 < (263:ℝ)/256)
  linarith only [compare,elementary]

private theorem terminal_endpoint_correction (a : ℕ) (ha : 2048 ≤ a) :
    Real.log 4 * (Real.log ((2:ℝ)^a))⁻¹ ≤ 2/2048 := by
  have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
  have base : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logFour : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_pow, logFour]
  have raw : (2*Real.log 2) * ((a:ℝ)*Real.log 2)⁻¹ = 2/(a:ℝ) := by
    field_simp [ap.ne',base.ne']
  rw [raw]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast ha)

private theorem terminal_mass_from_log {X a : ℕ} (ha : 2048 ≤ a) {c : ℝ}
    (nonnegative : 0 ≤ c)
    (logarithm : 2^a < X → Real.log (Real.log X/Real.log ((2:ℝ)^a)) ≤ c) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ Real.log 4*c + 2/2048 := by
  by_cases existsRange : 2^a < X
  · have larger : 1 < (2:ℕ)^a := one_lt_pow₀ (by decide) (by omega)
    have estimate := reciprocal_truncated_shell larger existsRange.le
    push_cast at estimate
    rw [mul_add] at estimate
    exact estimate.trans (add_le_add
      (mul_le_mul_of_nonneg_left (logarithm existsRange) (Real.log_nonneg (by norm_num)))
      (terminal_endpoint_correction a ha))
  · have empty : (Ioc (2^a) X).filter Nat.Prime = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      exact existsRange (lo.trans_le hi)
    rw [empty,sum_empty]
    positivity

private theorem logarithm_ratio_of_scale {a X k l : ℕ} (ha : 2048 ≤ a) (hx : 2^a < X)
    (hk : 0 < k) (scale : X^k ≤ ((2:ℕ)^a)^l) :
    Real.log (X:ℝ)/Real.log ((2:ℝ)^a) ≤ (l:ℝ)/k := by
  have Xpos : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have two : 1 < (2:ℝ)^a := one_lt_pow₀ (by norm_num) (by omega)
  have lpos : 0 < Real.log ((2:ℝ)^a) := Real.log_pos two
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have raised : (X:ℝ)^k ≤ ((2:ℝ)^a)^l := by exact_mod_cast scale
  have compare := Real.log_le_log (pow_pos Xpos _) raised
  rw [Real.log_pow, Real.log_pow] at compare
  exact (div_le_div_iff₀ lpos kp).mpr (by linarith only [compare])

theorem last_block_mass_high {a X : ℕ} (ha : 2048 ≤ a) (scale : X^5 ≤ ((2:ℕ)^a)^6) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 3/10 := by
  have estimate := terminal_mass_from_log (X:=X) ha (c:=(1:ℝ)/5) (by norm_num) (by
    intro hx
    have ratio := logarithm_ratio_of_scale ha hx (by decide : 0 < 5) scale
    have xlarge : 1 < (X:ℝ) := by
      exact_mod_cast (show 1 < X from (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : a ≠ 0)).trans hx)
    have logX := Real.log_pos xlarge
    have logA := Real.log_pos (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a ≠ 0))
    have upper := Real.log_le_log (div_pos logX logA) ratio
    have small := Real.log_le_sub_one_of_pos (by norm_num : 0<(6:ℝ)/5)
    norm_num at upper
    linarith only [upper,small])
  have logFour : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [logFour] at estimate
  linarith only [estimate,Real.log_two_lt_d9]

theorem last_block_mass_middle {a X : ℕ} (ha : 2048 ≤ a) (scale : X^13 ≤ ((2:ℕ)^a)^20) :
    (∑ p ∈ (Ioc (2^a) X).filter Nat.Prime, (p:ℝ)⁻¹) ≤ 61/100 := by
  have estimate := terminal_mass_from_log (X:=X) ha (c:=(7:ℝ)/16) (by norm_num) (by
    intro hx
    have ratio := logarithm_ratio_of_scale ha hx (by decide : 0 < 13) scale
    have xlarge : 1 < (X:ℝ) := by
      exact_mod_cast (show 1 < X from (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : a ≠ 0)).trans hx)
    have logX := Real.log_pos xlarge
    have logA := Real.log_pos (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : a ≠ 0))
    have upper := Real.log_le_log (div_pos logX logA) ratio
    exact upper.trans upper_log_twenty_thirteenths)
  have logFour : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num
  rw [logFour] at estimate
  linarith only [estimate,Real.log_two_lt_d9]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.last_block_mass_high
#print axioms Fleet687.Bonferroni.last_block_mass_middle
