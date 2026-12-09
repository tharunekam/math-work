import Mathlib

noncomputable section

open scoped BigOperators

namespace WastlundRankFourSeparator

/-- The coefficient sextic in a common basis centered at the disk endpoint. -/
def shape (a b : ℝ) (c : Fin 5 → ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) + (1-w) * ((b : ℂ) + ∑ j, (c j : ℂ) * w^(j.val+1))

private theorem inverse_re {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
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

/-- A certified piece lies in the common open half-plane after division by
the same nonzero factor for every piece. The closed unit disk is allowed. -/
theorem separator_re {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1)
    (a b : ℝ) (c : Fin 5 → ℝ) (ha : 0 < a)
    (hgap : (∑ j, |c j|) < a/2+b) :
    0 < (shape a b c w / (1-w)).re := by
  let T : ℂ := ∑ j, (c j : ℂ) * w^(j.val+1)
  have hT : ‖T‖ ≤ ∑ j, |c j| := by
    calc
      _ ≤ ∑ j : Fin 5, ‖(c j : ℂ) * w^(j.val+1)‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro j _
        have hp : ‖w‖^(j.val+1) ≤ 1 := by
          simpa using (pow_le_pow_left₀ (norm_nonneg w) hw (j.val+1))
        rw [norm_mul, norm_pow]
        simpa [Real.norm_eq_abs] using
          (mul_le_mul_of_nonneg_left hp (norm_nonneg (c j : ℂ)))
  have hlow := (abs_le.mp ((Complex.abs_re_le_norm T).trans hT)).1
  have he : shape a b c w / (1-w) = (a : ℂ) * (1-w)⁻¹ + ((b : ℂ) + T) := by
    change ((a : ℂ)+(1-w)*((b : ℂ)+T))/(1-w) = _
    field_simp [sub_ne_zero.mpr (Ne.symm hne)] <;> ring
  rw [he]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hscale := mul_le_mul_of_nonneg_left (inverse_re hw hne) ha.le
  linarith

/-- Nonnegative real weights, at least one positive, preserve nonvanishing
of the sum on the whole closed disk, including the separator's endpoint. -/
theorem weighted_ne_zero {ι : Type*} [Fintype ι] (weight a b : ι → ℝ)
    (c : ι → Fin 5 → ℝ) (hweight : ∀ i, 0 ≤ weight i)
    (hpos : ∃ i, 0 < weight i) (ha : ∀ i, 0 < a i)
    (hgap : ∀ i, (∑ j, |c i j|) < a i/2+b i)
    (w : ℂ) (hw : ‖w‖ ≤ 1) :
    (∑ i, (weight i : ℂ) * shape (a i) (b i) (c i) w) ≠ 0 := by
  classical
  have positive (F : ι → ℂ) (hF : ∀ i, 0 < (F i).re) :
      0 < (∑ i, (weight i : ℂ) * F i).re := by
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (hweight i) (hF i).le)
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_univ _, mul_pos hi (hF i)⟩
  by_cases h : w = 1
  · subst w
    intro hz
    have hp := positive (fun i => shape (a i) (b i) (c i) 1)
      (fun i => by simpa [shape] using ha i)
    rw [hz, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  · intro hz
    have hp := positive (fun i => shape (a i) (b i) (c i) w / (1-w))
      (fun i => separator_re hw h (a i) (b i) (c i) (ha i) (hgap i))
    have he : (∑ i, (weight i : ℂ) * (shape (a i) (b i) (c i) w / (1-w))) = 0 := by
      calc
        _ = (∑ i, (weight i : ℂ) * shape (a i) (b i) (c i) w) * (1-w)⁻¹ := by
          simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
        _ = 0 := by rw [hz, zero_mul]
    rw [he, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp

end WastlundRankFourSeparator
