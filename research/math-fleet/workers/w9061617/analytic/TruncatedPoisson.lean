import FourierModeEstimate
import BilateralWindowTail

namespace Fleet687.ClassicalPairs
open Set Finset

/-- Sharp Poisson summation with an absolute error for the finite block of modes.
The height K need only dominate the largest phase slope on the interval. -/
theorem truncated_poisson_window {a b K : ℕ} (ab : a ≤ b) (hK : 0<K)
    (F : ℝ → ℂ) (hF : Continuous F) (p dp : ℝ → ℝ) {M : ℝ} (mK : M ≤ K)
    (pbound : ∀ x ∈ uIcc (a:ℝ) b, |p x| ≤ M)
    (df : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt F (Complex.I*(p x:ℂ)*F x) x)
    (hp : ∀ x ∈ uIcc (a:ℝ) b, HasDerivAt p (dp x) x)
    (cdp : ContinuousOn dp (uIcc (a:ℝ) b)) (normF : ∀ x ∈ uIcc (a:ℝ) b, ‖F x‖=1)
    (sign : (∀ x ∈ uIcc (a:ℝ) b, 0 ≤ dp x) ∨ (∀ x ∈ uIcc (a:ℝ) b, dp x ≤ 0)) :
    ‖((∑ n ∈ Ico a b, F n)/2 + (∑ n ∈ Ico a b, F ((n:ℝ)+1))/2) -
      (windowMode a b F 0 + ∑ n ∈ range K,
        (windowMode a b F ((n:ℤ)+1)+windowMode a b F (-((n:ℤ)+1))))‖ ≤ 16 := by
  let v := fun k:ℤ ↦ (windowMode a b F k+windowMode a b F (-k))/2
  have even (k:ℤ) : v (-k)=v k := by simp [v,add_comm]
  have m0 : 0 ≤ M := (abs_nonneg _).trans (pbound _ left_mem_uIcc)
  have bound (n:ℕ) (hn:K<n) : ‖v n‖ ≤ 8*M/(n:ℝ)^2 := by
    have n0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have far := far_window_mode ab F p dp pbound df hp cdp normF sign (k:=(n:ℤ))
      (by simpa only [Int.cast_natCast,abs_of_pos n0] using n0)
      (by rw [Int.cast_natCast,abs_of_pos n0]; exact mK.trans (by exact_mod_cast hn.le))
    simpa only [v,Int.cast_natCast] using far
  obtain ⟨sum,cut⟩ := even_series_truncation v even hK (mul_nonneg (by norm_num) m0) bound
  have identity := (symmetric_poisson_window ab hF sum).tsum_eq
  change (∑' k, v k)=_ at identity
  rw [identity] at cut
  have zero : v 0=windowMode a b F 0 := by simp [v] <;> ring
  rw [zero,Finset.mul_sum] at cut
  have cancel (n:ℕ) : 2*v ((n:ℤ)+1)=
      windowMode a b F ((n:ℤ)+1)+windowMode a b F (-((n:ℤ)+1)) := by dsimp [v]; ring
  simp only [cancel] at cut
  refine cut.trans ((div_le_iff₀ (by exact_mod_cast hK : (0:ℝ)<K)).mpr ?_)
  linarith

#print axioms truncated_poisson_window
end Fleet687.ClassicalPairs
