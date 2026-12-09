import RankFourSeparator

noncomputable section

open scoped BigOperators

namespace WastlundRankFourSharpSeparator

open WastlundRankFourSeparator

private theorem real_inverse {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    (1/2 : ℝ) ≤ ((1-w)⁻¹).re := by
  have hd : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr
    (sub_ne_zero.mpr (Ne.symm hne))
  have hw' : Complex.normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    simpa using (pow_le_pow_left₀ (norm_nonneg w) hw 2)
  rw [Complex.inv_re, le_div_iff₀ hd]
  rw [Complex.normSq_apply] at hw'
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  nlinarith

/-- Subtract the common real endpoint contribution of each row. The corrected
real part stays strictly positive even if the row endpoint itself is negative. -/
theorem corrected {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1)
    (a b : ℝ) (c : Fin 5 → ℝ) (hg : (∑ j, |c j|) < a/2+b) :
    0 < (shape a b c w / (1-w)).re - a * (((1-w)⁻¹).re - 1/2) := by
  let T : ℂ := ∑ j, (c j : ℂ)*w^(j.val+1)
  have ht : ‖T‖ ≤ ∑ j, |c j| := by
    calc
      _ ≤ ∑ j : Fin 5, ‖(c j : ℂ)*w^(j.val+1)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hp : ‖w‖^(j.val+1) ≤ 1 := by
          simpa using (pow_le_pow_left₀ (norm_nonneg w) hw (j.val+1))
        rw [norm_mul, norm_pow]
        simpa [Real.norm_eq_abs] using
          (mul_le_mul_of_nonneg_left hp (norm_nonneg (c j : ℂ)))
  have hlo := (abs_le.mp ((Complex.abs_re_le_norm T).trans ht)).1
  have he : shape a b c w / (1-w) = (a : ℂ)*(1-w)⁻¹ + ((b:ℂ)+T) := by
    change ((a:ℂ)+(1-w)*((b:ℂ)+T))/(1-w) = _
    field_simp [sub_ne_zero.mpr (Ne.symm hne)] <;> ring
  rw [he]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-- A common disk separator for signed endpoints: only the aggregated endpoint
must be nonnegative. A zero is possible exactly at the disk endpoint and there
its occurrence is equivalent to equality of that single real endpoint sum. -/
theorem zero_iff {ι : Type*} [Fintype ι] (W A B : ι → ℝ) (C : ι → Fin 5 → ℝ)
    (hW : ∀ i, 0 ≤ W i) (hpos : ∃ i, 0 < W i)
    (ha : 0 ≤ ∑ i, W i*A i) (hg : ∀ i, (∑ j, |C i j|) < A i/2+B i)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    (∑ i, (W i : ℂ)*shape (A i) (B i) (C i) w) = 0 ↔
      w = 1 ∧ (∑ i, W i*A i) = 0 := by
  classical
  by_cases h : w = 1
  · subst w
    have he : (∑ i, (W i : ℂ) * shape (A i) (B i) (C i) 1) =
        (((∑ i, W i*A i) : ℝ) : ℂ) := by push_cast; simp [shape]
    rw [he, Complex.ofReal_eq_zero]
    exact ⟨fun hh => ⟨rfl,hh⟩, fun hh => hh.2⟩
  · refine ⟨fun hz => ?_, fun hr => (h hr.1).elim⟩
    let D := ((1-w)⁻¹).re - 1/2
    let F := fun i => (shape (A i) (B i) (C i) w / (1-w)).re
    have hd : 0 ≤ D := sub_nonneg.mpr (real_inverse hw h)
    have hgood : 0 < ∑ i, W i*(F i-A i*D) := by
      apply Finset.sum_pos' (fun i _ => mul_nonneg (hW i) (corrected hw h _ _ _ (hg i)).le)
      obtain ⟨i,hi⟩ := hpos
      exact ⟨i, Finset.mem_univ _, mul_pos hi (corrected hw h _ _ _ (hg i))⟩
    have hcomplex : (∑ i, (W i : ℂ)*(shape (A i) (B i) (C i) w / (1-w))) = 0 := by
      calc
        _ = (∑ i, (W i : ℂ)*shape (A i) (B i) (C i) w)*(1-w)⁻¹ := by
          simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
        _ = 0 := by rw [hz,zero_mul]
    have hr := congrArg Complex.re hcomplex
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] at hr
    have hsum : (∑ i, W i*F i) = 0 := hr
    have hnon := mul_nonneg ha hd
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul] at hgood
    rw [hsum] at hgood
    linarith

end WastlundRankFourSharpSeparator
