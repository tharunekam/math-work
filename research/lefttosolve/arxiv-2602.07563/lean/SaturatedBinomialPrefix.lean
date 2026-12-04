import Mathlib

noncomputable section
namespace WastlundSaturatedBinomialPrefix

/-- Prefix including the term of index n. -/
def partialSum (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | n+1 => partialSum w n + w (n+1)

/-- For coefficients of (1-c)^b every ordinary finite Taylor partialSum is
positive in the entire endpoint application. The proof uses no infinite
binomial expansion, including when b is nonintegral. -/
theorem positive {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hc1 : c < 1)
    (hbc : b*c ≤ 1-c) (w : ℕ → ℝ) (hw0 : w 0 = 1)
    (step : ∀ n : ℕ, w (n+1) = (c*((n:ℝ)-b)/((n:ℝ)+1))*w n) :
    ∀ n, 0 < partialSum w n := by
  have hw1 : w 1 = -(b*c) := by simpa [hw0, mul_comm] using step 0
  by_cases small : b ≤ 1
  · have lower : ∀ n : ℕ, -(1-c)*c^n ≤ w (n+1) := by
      intro n
      induction n with
      | zero => simp [hw1]; linarith
      | succ n ih =>
        let q : ℝ := c*((n:ℝ)+1-b)/((n:ℝ)+1+1)
        have hn : 0 ≤ (n:ℝ) := by positivity
        have q0 : 0 ≤ q := by
          dsimp [q]
          exact div_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)
        have qc : q ≤ c := by
          dsimp [q]
          apply (div_le_iff₀ (by linarith : 0 < (n:ℝ)+1+1)).mpr
          exact mul_le_mul_of_nonneg_left (by linarith) hc.le
        have ha : -(1-c)*c^n ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hc.le _)
        rw [step (n+1), Nat.cast_add, Nat.cast_one, pow_succ]
        change -(1-c)*(c^n*c) ≤ q*w (n+1)
        calc
          _ = c*(-(1-c)*c^n) := by ring
          _ ≤ q*(-(1-c)*c^n) := mul_le_mul_of_nonpos_right qc ha
          _ ≤ _ := mul_le_mul_of_nonneg_left ih q0
    have prefixLower : ∀ n : ℕ, c^n ≤ partialSum w n := by
      intro n
      induction n with
      | zero => simp [partialSum, hw0]
      | succ n ih =>
        rw [partialSum, pow_succ]
        nlinarith only [ih, lower n]
    exact fun n => lt_of_lt_of_le (pow_pos hc _) (prefixLower n)
  · have hb1 : 1 ≤ b := by linarith
    have chalf : c ≤ 1/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb1) hc.le]
    have bc_lt : b*c < 1 := by linarith
    have hw2 : 0 ≤ w 2 := by
      rw [step 1, hw1]
      norm_num only [Nat.cast_one]
      apply mul_nonneg_of_nonpos_of_nonpos
      · apply div_nonpos_of_nonpos_of_nonneg
        · exact mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith)
        · norm_num
      · exact neg_nonpos.mpr (mul_nonneg hb hc.le)
    have decay (n : ℕ) (hn : 1 ≤ n) : 2*|w (n+1)| ≤ |w n| := by
      have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
      have den : 0 < (n:ℝ)+1 := by linarith
      have cq : |c*((n:ℝ)-b)/((n:ℝ)+1)| ≤ 1/2 := by
        rw [abs_div,abs_of_pos den,abs_mul,abs_of_pos hc]
        apply (div_le_iff₀ den).mpr
        by_cases h : b ≤ (n:ℝ)
        · rw [abs_of_nonneg (sub_nonneg.mpr h)]
          nlinarith [mul_nonneg (show 0 ≤ 1/2-c by linarith) (sub_nonneg.mpr h)]
        · rw [abs_of_nonpos (by linarith : (n:ℝ)-b ≤ 0)]
          nlinarith [mul_nonneg hc.le (show 0 ≤ (n:ℝ) by linarith)]
      rw [step n, abs_mul]
      nlinarith only [mul_le_mul_of_nonneg_right cq (abs_nonneg (w n))]
    have reserve : ∀ j : ℕ, 1-b*c+|w (j+2)| ≤ partialSum w (j+2) := by
      intro j
      induction j with
      | zero => simp [partialSum, hw0, hw1, abs_of_nonneg hw2] <;> ring_nf
      | succ j ih =>
        change 1-b*c+|w ((j+2)+1)| ≤ partialSum w (j+2)+w ((j+2)+1)
        have hd := decay (j+2) (by omega)
        linarith only [ih, hd, neg_abs_le (w ((j+2)+1))]
    intro n
    cases n with
    | zero => simp [partialSum, hw0]
    | succ n =>
      cases n with
      | zero => simp [partialSum,hw0,hw1]; linarith
      | succ j =>
        have hh := reserve j
        have hn := abs_nonneg (w (j+2))
        change 0 < partialSum w (j+2)
        linarith

end WastlundSaturatedBinomialPrefix
