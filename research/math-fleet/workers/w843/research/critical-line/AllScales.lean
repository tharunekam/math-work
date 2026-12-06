import Normalized
import CanonicalPhases

/-! The logarithmic phase differs by a unit factor on each dyadic interval. Combining all scales gives the required global bound. -/

namespace Fleet687.ClassicalPairs

open Finset Expdb
open scoped FourierTransform

/-- Rescaling a logarithmic phase changes the entire sum by a single unit factor. -/
theorem phase_norm (T : ℝ) {P m : ℕ} (pos : 1 ≤ P) :
    ‖∑ n ∈ Icc P m, É.æ (É.Ý T n)‖ =
      ‖exponentialSumAt Real.log T P P m‖ := by
  have pn : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have factor : (∑ n ∈ Icc P m, É.æ (É.Ý T n)) =
      É.æ (T*Real.log P) * exponentialSumAt Real.log T P P m := by
    rw [exponentialSumAt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    have nn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
    calc
      É.æ (É.Ý T n) = É.æ (T*Real.log P + T*Real.log ((n:ℝ)/P)) := by
        congr 1
        rw [É.Ý, Real.log_div nn.ne' pn.ne']
        ring
      _ = É.æ (T*Real.log P) * oscillatory Real.log T P n := by
        rw [É.Ř]
        exact congrArg (fun z : ℂ => É.æ (T*Real.log P) * z) (Real.fourierChar_apply _).symm
  rw [factor, norm_mul, É.Η, one_mul]

/-- Uniform square-root-normalized dyadic sums throughout the Euler–Maclaurin range. -/
theorem all_scales {ε : ℝ} (loss : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (T : ℝ) (P m : ℕ), 1 ≤ T → 1 ≤ P →
      P ≤ m → m < 2*P → (P:ℝ) ≤ 256*T^2 →
      ‖∑ n ∈ Icc P m, É.æ (É.Ý T n)‖ ≤ C * Real.sqrt (P:ℝ) * T^((27:ℝ)/164+ε) := by
  obtain ⟨c, c₁, hsum⟩ := normalized_log_sum loss
  refine ⟨max c 64, c₁.trans (le_max_left _ _), ?_⟩
  intro T P m ht hp left right bound
  have p₁ : (1 : ℝ) ≤ P := by exact_mod_cast hp
  have sq : 0 ≤ Real.sqrt (P:ℝ) := Real.sqrt_nonneg _
  have t₀ : 0 < T := zero_lt_one.trans_le ht
  have hpow : 1 ≤ T^((27:ℝ)/164+ε) := Real.one_le_rpow ht (by linarith)
  rcases le_total (P:ℝ) T with small | large
  · rw [phase_norm T hp]
    have segment : IsDyadicSubinterval (P:ℝ) P m := ⟨le_rfl, by exact_mod_cast right.le⟩
    exact (hsum T P P m p₁ small segment).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) sq) (by positivity))
  · calc
      _ ≤ 64*Real.sqrt (P:ℝ) := É.w843_large_dyadic t₀ hp left right large bound
      _ ≤ max c 64 * Real.sqrt (P:ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) sq
      _ ≤ max c 64 * Real.sqrt (P:ℝ) * T^((27:ℝ)/164+ε) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) sq) hpow

#print axioms phase_norm
#print axioms all_scales

end Fleet687.ClassicalPairs
