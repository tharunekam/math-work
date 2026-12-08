import Mathlib

namespace E138Regularity.Higher

/-- An explicit ordinary pigeonhole horizon pays the linear drift cost
and keeps at least one fourth of the binary or natural logarithmic
host scale. All floor operations are performed on natural numbers. -/
theorem original_drift_horizon {p C : ℕ} (cost : 0 < C) (reserve : (4*C)^2 ≤ p) :
    let H := Nat.sqrt (p/C)
    1 < H ∧ H < p ∧ C*H^2 ≤ p ∧ (p:ℝ) ≤ (H:ℝ)^4 := by
  intro H
  have four : 1 < 4*C := by omega
  have sq : 4*C ≤ (4*C)^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left (4*C) four.le
  have Cp : C ≤ p := (show C ≤ 4*C by omega).trans (sq.trans reserve)
  have pp : 0 < p := cost.trans_le Cp
  have huge : 1 < p := four.trans_le (sq.trans reserve)
  have hp : 0 < H := Nat.sqrt_pos.mpr (Nat.div_pos Cp cost)
  have fit : C*H^2 ≤ p :=
    (Nat.mul_le_mul_left C (Nat.sqrt_le' (p/C))).trans (Nat.mul_div_le p C)
  have next : p/C < (H+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self H)
  have upper : p < C*(H+1)^2 := by
    simpa only [mul_comm C] using (Nat.div_lt_iff_lt_mul cost).mp next
  have doubled : (H+1)^2 ≤ (2*H)^2 := Nat.pow_le_pow_left (by omega) 2
  have slack : p < (4*C)*H^2 := by
    calc
      p < C*(H+1)^2 := upper
      _ ≤ C*(2*H)^2 := Nat.mul_le_mul_left C doubled
      _ = _ := by ring
  have smaller : p*p < p*H^4 := by
    calc
      p*p < p*((4*C)*H^2) := Nat.mul_lt_mul_of_pos_left slack pp
      _ ≤ ((4*C)*H^2)*((4*C)*H^2) := Nat.mul_le_mul_right _ slack.le
      _ = (4*C)^2*H^4 := by ring
      _ ≤ p*H^4 := Nat.mul_le_mul_right _ reserve
  have fourth : p < H^4 := by
    by_contra! h
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left p h)) smaller
  have one : 1 < H := by
    by_contra! h
    have small : H=1 := by omega
    rw [small] at fourth
    norm_num at fourth
    omega
  have less : H < p := (Nat.sqrt_le_sqrt (Nat.div_le_self p C)).trans_lt (Nat.sqrt_lt_self huge)
  exact ⟨one, less, fit, by exact_mod_cast fourth.le⟩

/-- The numerical input and output of the quantitative Bohr-parameter
theorem transfer to the original host without an unquantified cutoff. -/
theorem transfer_drift_horizon_log {p C : ℕ} (cost : 0 < C) (reserve : (4*C)^2 ≤ p)
    {R ρ : ℝ} (Rpos : 0 < R) (budget : 64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ)) :
    let H := Nat.sqrt (p/C)
    1 < H ∧ H < p ∧ C*H^2 ≤ p ∧ 16*R*Real.log (64/ρ) ≤ Real.log (H:ℝ) ∧
      Real.exp (Real.log (p:ℝ)/(64*R)) ≤ Real.exp (Real.log (H:ℝ)/(16*R)) := by
  intro H
  obtain ⟨large, small, fit, power⟩ := original_drift_horizon cost reserve
  have pp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have logBound : Real.log (p:ℝ) ≤ 4*Real.log (H:ℝ) := by
    calc
      Real.log (p:ℝ) ≤ Real.log ((H:ℝ)^4) := Real.log_le_log pp power
      _ = 4*Real.log (H:ℝ) := by
        rw [Real.log_pow]
        norm_num
  refine ⟨large, small, fit, by linarith only [budget, logBound], Real.exp_le_exp.mpr ?_⟩
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have compared := mul_le_mul_of_nonneg_right logBound Rpos.le
  linarith only [compared]

end E138Regularity.Higher
