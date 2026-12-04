import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundRankFiveBoxSeparator

/-- Ascending coefficient list, evaluated by Horner's rule. -/
def eval (w : ℂ) : List ℤ → ℂ
  | [] => 0
  | a :: r => (a : ℂ) + w * eval w r

/-- Absolute coefficient mass with integer codomain for reflected arithmetic. -/
def mass : List ℤ → ℤ
  | [] => 0
  | a :: r => |a| + mass r

theorem norm_eval_le {w : ℂ} (hw : ‖w‖ ≤ 1) (xs : List ℤ) :
    ‖eval w xs‖ ≤ (mass xs : ℝ) := by
  induction xs with
  | nil => simp [eval, mass]
  | cons a r ih =>
    calc
      ‖eval w (a :: r)‖ ≤ ‖(a : ℂ)‖ + ‖w * eval w r‖ := norm_add_le _ _
      _ = |(a : ℝ)| + ‖w‖ * ‖eval w r‖ := by
        rw [norm_mul]
        congr 1
        exact_mod_cast (Complex.norm_real (a : ℝ)).trans (Real.norm_eq_abs _)
      _ ≤ |(a : ℝ)| + ‖eval w r‖ := by
        exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg _) hw) _
      _ ≤ (mass (a :: r) : ℝ) := by
        simpa [mass] using (add_le_add_left ih |(a : ℝ)|)

def good : List ℤ → Bool
  | [] => false
  | a :: r => decide (mass r < a)

theorem eval_re_pos {w : ℂ} (hw : ‖w‖ ≤ 1) {xs : List ℤ} (h : good xs = true) :
    0 < (eval w xs).re := by
  cases xs with
  | nil => simp [good] at h
  | cons a r =>
    have hi : mass r < a := of_decide_eq_true h
    have ha : (mass r : ℝ) < (a : ℝ) := by exact_mod_cast hi
    have hn : ‖w * eval w r‖ ≤ (mass r : ℝ) := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans (norm_eval_le hw r)
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
    simpa [eval] using (by linarith : 0 < (a : ℝ) + (w * eval w r).re)

/-- The same polynomial multiplier is used by every row in the selected patch. -/
theorem patch {ι : Type*} [Fintype ι] {w B : ℂ} (hw : ‖w‖ ≤ 1)
    (weight : ι → ℝ) (rows : ι → List ℤ) (spectral : ι → ℂ)
    (hw0 : ∀ i, 0 ≤ weight i) (hwpos : ∃ i, 0 < weight i)
    (hg : ∀ i, good (rows i) = true)
    (hh : ∀ i, B * spectral i = eval w (rows i)) :
    (∑ i, (weight i : ℂ) * spectral i) ≠ 0 := by
  classical
  intro he
  have hp : 0 < ∑ i, weight i * (eval w (rows i)).re := by
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hw0 i) (eval_re_pos hw (hg i)).le)
    obtain ⟨i,hi⟩ := hwpos
    exact ⟨i, Finset.mem_univ _, mul_pos hi (eval_re_pos hw (hg i))⟩
  have hz : (∑ i, (weight i : ℂ) * eval w (rows i)) = 0 := by
    calc
      _ = B * ∑ i, (weight i : ℂ) * spectral i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hh i]
        ring
      _ = 0 := by rw [he, mul_zero]
  have hr := congrArg Complex.re hz
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hr
  linarith

end WastlundRankFiveBoxSeparator
