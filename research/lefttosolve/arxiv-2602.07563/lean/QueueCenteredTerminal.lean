import Mathlib

open scoped BigOperators
namespace WastlundQueueCenteredTerminal

/-- A missing linear term leaves a geometric margin on every prefix. -/
theorem prefix_bound (c : ℕ → ℂ) (h0 : c 0 = 1) (h1 : c 1 = 0)
    (h : ∀ d : ℕ, 2 ≤ d → ‖c d‖ ≤ (1/2 : ℝ)^d) (p : ℕ) :
    ‖(∑ d ∈ Finset.range (p+2), c d) - 1‖ ≤ 1/2 - (1/2 : ℝ)^(p+1) := by
  induction p with
  | zero => norm_num [Finset.sum_range_succ, h0, h1]
  | succ p ih =>
    rw [show p.succ + 2 = (p+2)+1 by omega, Finset.sum_range_succ]
    rw [show (∑ d ∈ Finset.range (p+2), c d) + c (p+2) - 1 =
      ((∑ d ∈ Finset.range (p+2), c d) - 1) + c (p+2) by ring]
    refine (norm_add_le _ _).trans ?_
    have ht := add_le_add ih (h (p+2) (by omega))
    convert ht using 1 <;> first | rfl | (simp only [Nat.succ_eq_add_one, show p+2=(p+1)+1 by omega, pow_succ]; ring)

/-- Exclusion theorem for the centered, binomially marked polynomial. -/
theorem binomial_nonzero (k : ℕ) (hk : 1 ≤ k) (w : ℂ) (b : ℝ) (hb : 0 ≤ b)
    (t : ℕ → ℂ) (h0 : t 0 = 1) (h1 : t 1 = 0)
    (ht : ∀ d ≤ k, ‖t d‖ ≤ (d.factorial : ℝ)*b^d)
    (hs : (k : ℝ)*‖w‖*b ≤ 1/2) :
    (∑ d ∈ Finset.range (k+1), (k.choose d : ℂ)*w^d*t d) ≠ 0 := by
  let c (d : ℕ) : ℂ := (k.choose d : ℂ)*w^d*t d
  have hc0 : c 0 = 1 := by simp [c,h0]
  have hc1 : c 1 = 0 := by simp [c,h1]
  have hc (d : ℕ) (_ : 2 ≤ d) : ‖c d‖ ≤ (1/2 : ℝ)^d := by
    by_cases hd : d ≤ k
    · have hn := Nat.descFactorial_le_pow k d
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hn
      have hh : (d.factorial : ℝ)*(k.choose d : ℝ) ≤ (k : ℝ)^d := by exact_mod_cast hn
      calc
        ‖c d‖ = ((k.choose d : ℝ)*‖w‖^d)*‖t d‖ := by simp [c,norm_mul,norm_pow]
        _ ≤ ((k.choose d : ℝ)*‖w‖^d)*((d.factorial : ℝ)*b^d) :=
          mul_le_mul_of_nonneg_left (ht d hd) (by positivity)
        _ = ((d.factorial : ℝ)*(k.choose d : ℝ))*(‖w‖^d*b^d) := by ring
        _ ≤ (k : ℝ)^d*(‖w‖^d*b^d) := mul_le_mul_of_nonneg_right hh (by positivity)
        _ = ((k : ℝ)*‖w‖*b)^d := by simp only [mul_pow]; ring
        _ ≤ (1/2 : ℝ)^d := pow_le_pow_left₀ (by positivity) hs d
    · simp [c, Nat.choose_eq_zero_of_lt (show k < d by omega)] <;> positivity
  have H := prefix_bound c hc0 hc1 hc (k-1)
  rw [show k-1+2 = k+1 by omega] at H
  change (∑ d ∈ Finset.range (k+1), c d) ≠ 0
  intro hz
  rw [hz] at H
  have H' : (1 : ℝ) ≤ 1/2 - (1/2 : ℝ)^(k-1+1) := by
    simpa only [zero_sub, norm_neg, norm_one] using H
  have hn : 0 ≤ (1/2 : ℝ)^(k-1+1) := by positivity
  linarith

end WastlundQueueCenteredTerminal
