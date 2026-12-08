import Mathlib

namespace E138Regularity.Higher

noncomputable def uniformFreimanRank (η : ℝ) (r : ℕ) : ℕ :=
  ⌈128*(Real.log 2+((4096*r^2*(r+2)^2 : ℕ) : ℝ)*Real.log (1/η))⌉₊

private theorem linear_le_dyadic (t : ℕ) : t ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    have positive : 0 < 2^t := by positivity
    omega

private theorem integer_rank_budget (t : ℕ) :
    128*(1+4096*t^2*(t+2)^2*t) ≤ 2^(24+5*t) := by
  let B := 2^t
  have tb : t ≤ B := linear_le_dyadic t
  have bp : 0 < B := by dsimp only [B]; positivity
  have shifted : t+2 ≤ 3*B := by omega
  calc
    _ ≤ 128*(1+4096*B^2*(3*B)^2*B) := by gcongr
    _ = 128+4718592*B^5 := by ring
    _ ≤ 16777216*B^5 := by
      have positive : 0 < B^5 := by positivity
      omega
    _ = _ := by
      rw [show 5*t=t*5 by omega, pow_add, pow_mul]
      norm_num [B]

/-- Explicit dependence on one binary log-density variable: the
one-dimensional total rank has linear binary logarithm in t, including
the logarithmic radius factor from the genuine dense Bohr theorem. -/
theorem dyadic_original_freiman_rank {η : ℝ} (t : ℕ)
    (floor : 1/(2:ℝ)^t ≤ η) : uniformFreimanRank η t ≤ 2^(24+5*t) := by
  have two : 0 < (2:ℝ)^t := by positivity
  have positive : 0 < η := (div_pos zero_lt_one two).trans_le floor
  have inverse : 1/η ≤ (2:ℝ)^t := (div_le_iff₀ positive).mpr
    (by simpa only [mul_comm η] using (div_le_iff₀ two).mp floor)
  have logTwo : Real.log 2 ≤ 1 := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have logBound : Real.log (1/η) ≤ (t:ℝ) := by
    calc
      _ ≤ Real.log ((2:ℝ)^t) := Real.log_le_log (by positivity) inverse
      _ = (t:ℝ)*Real.log 2 := Real.log_pow _ _
      _ ≤ (t:ℝ)*1 := mul_le_mul_of_nonneg_left logTwo (by positivity)
      _ = _ := mul_one _
  let U := 4096*t^2*(t+2)^2
  have bound : 128*(Real.log 2+(U:ℝ)*Real.log (1/η)) ≤
      ((2^(24+5*t) : ℕ) : ℝ) := by
    calc
      _ ≤ 128*(1+(U:ℝ)*(t:ℝ)) := by gcongr
      _ ≤ _ := by exact_mod_cast integer_rank_budget t
  simpa only [uniformFreimanRank, U, Nat.ceil_natCast] using Nat.ceil_le_ceil bound

/-- At most 2^t input maps at density at least 2^(-t) share total rank
at most 2^(24+6t), independently of all supports. -/
theorem dyadic_total_original_rank {η : ℝ} {u t : ℕ}
    (floor : 1/(2:ℝ)^t ≤ η) (count : u ≤ 2^t) :
    max 1 ((u:ℝ)*(uniformFreimanRank η t : ℝ)) ≤ (2:ℝ)^(24+6*t) := by
  have raw : u*uniformFreimanRank η t ≤ 2^(24+6*t) := by
    calc
      _ ≤ 2^t*2^(24+5*t) := Nat.mul_le_mul count (dyadic_original_freiman_rank t floor)
      _ = _ := by rw [← pow_add, show t+(24+5*t)=24+6*t by omega]
  apply max_le
  · have pos : 1 ≤ (2:ℕ)^(24+6*t) := by positivity
    exact_mod_cast pos
  · exact_mod_cast raw

end E138Regularity.Higher
