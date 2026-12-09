import PrimeLogBound

/-! A finite-sample bound for the exceptional large small-prime parts. -/

namespace A071324.PrimeShell

open Finset

theorem smoothLog_nonneg (Y n : ℕ) : 0 ≤ smoothLog Y n := by
  apply sum_nonneg
  intro p hp
  have hprime := (mem_filter.mp hp).2
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_le))

theorem smoothPart_bad_fraction_le (Y C X : ℕ) (hY : 2 ≤ Y) (hC : 0 < C) (hX : 0 < X) :
    ((((Icc 1 X).filter (fun n => Y ^ C < smoothPart Y n)).card : ℝ) / X) ≤ 4 / C := by
  classical
  let bad := (Icc 1 X).filter (fun n => Y ^ C < smoothPart Y n)
  have hrY : 0 < Real.log (Y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlower (n : ℕ) (hn : n ∈ bad) : (C : ℝ) * Real.log (Y : ℝ) ≤ smoothLog Y n := by
    have hpow : 0 < Y ^ C := pow_pos (by omega) _
    have hle : Y ^ C ≤ smoothPart Y n := (mem_filter.mp hn).2.le
    have hlog := Real.log_le_log (show 0 < ((Y ^ C : ℕ) : ℝ) by exact_mod_cast hpow)
      (show ((Y ^ C : ℕ) : ℝ) ≤ smoothPart Y n by exact_mod_cast hle)
    simpa only [Nat.cast_pow, Real.log_pow, log_smoothPart] using hlog
  have hsum : (bad.card : ℝ) * ((C : ℝ) * Real.log (Y : ℝ)) ≤
      (X : ℝ) * (4 * Real.log (Y : ℝ)) := by
    calc
      _ = ∑ _n ∈ bad, (C : ℝ) * Real.log (Y : ℝ) := by
        simp only [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ bad, smoothLog Y n := sum_le_sum hlower
      _ ≤ ∑ n ∈ Icc 1 X, smoothLog Y n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => smoothLog_nonneg Y n)
      _ ≤ _ := sum_smoothLog_le Y X hY
  apply (div_le_div_iff₀ (show 0 < (X : ℝ) by exact_mod_cast hX)
    (show 0 < (C : ℝ) by exact_mod_cast hC)).mpr
  change (bad.card : ℝ) * (C : ℝ) ≤ 4 * (X : ℝ)
  apply (mul_le_mul_iff_left₀ hrY).mp
  nlinarith only [hsum]

end A071324.PrimeShell
