import SquareQueue

namespace WastlundSquareQueue

def squareHold (k i d : ℝ) (w : ℂ) : ℂ :=
  ((1 - d / i : ℝ) : ℂ) + ((d * (k - i) / (i * k) : ℝ) : ℂ) * w

def squareInjection (k i d : ℝ) : ℂ := (((i - d + 1) / k : ℝ) : ℂ)

theorem affineNormLower (a b : ℝ) (w : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : 0 ≤ w.re) : b * ‖w‖ ≤ ‖(a : ℂ) + (b : ℂ) * w‖ := by
  have he : ‖(a : ℂ) + (b : ℂ) * w‖ ^ 2 =
      (a + b * w.re) ^ 2 + (b * w.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, pow_two]
  have hw2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, pow_two]
  have hs : (b * ‖w‖) ^ 2 ≤ ‖(a : ℂ) + (b : ℂ) * w‖ ^ 2 := by
    rw [mul_pow, hw2, he]
    nlinarith [mul_nonneg ha (mul_nonneg hb hw), sq_nonneg a]
  by_contra! hc
  have hpos : 0 < b * ‖w‖ := lt_of_le_of_lt (norm_nonneg _) hc
  nlinarith [mul_pos (sub_pos.mpr hc)
    (add_pos_of_pos_of_nonneg hpos (norm_nonneg ((a : ℂ) + (b : ℂ) * w)))]

theorem squareBounds {k i d : ℝ} (w : ℂ)
    (hd : 1 ≤ d) (hdi : d ≤ i) (hik : i + 1 ≤ k)
    (hw : 0 ≤ w.re) (hbig : 3 * k * (k - 1) ≤ ‖w‖) :
    3 ≤ ‖squareHold k i d w‖ ∧ ‖squareInjection k i d‖ ≤ 1 := by
  have hi : 0 < i := by linarith
  have hk : 0 < k := by linarith
  have hp : 0 < i * k := mul_pos hi hk
  have ha : 0 ≤ 1 - d / i := sub_nonneg.mpr ((div_le_one hi).2 hdi)
  have hdiff : 1 ≤ k - i := by linarith
  have hnum : 1 ≤ d * (k - i) := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ d * (k - i) := mul_le_mul hd hdiff (by norm_num) (by linarith)
  have hb : 0 ≤ d * (k - i) / (i * k) := div_nonneg (by linarith) hp.le
  have hwgt : 3 ≤ d * (k - i) / (i * k) * ‖w‖ := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hp).2
    calc
      3 * (i * k) ≤ 3 * k * (k - 1) := by
        nlinarith [mul_nonneg hk.le (by linarith : 0 ≤ k - 1 - i)]
      _ ≤ ‖w‖ := hbig
      _ ≤ d * (k - i) * ‖w‖ := by
        simpa using mul_le_mul_of_nonneg_right hnum (norm_nonneg w)
  constructor
  · exact hwgt.trans (affineNormLower _ _ w ha hb hw)
  · have hv : 0 ≤ (i - d + 1) / k := div_nonneg (by linarith) hk.le
    change ‖(((i - d + 1) / k : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
    exact (div_le_one hk).2 (by linarith)

theorem capCoordinates {k : ℝ} {u : ℂ} (hk : 2 ≤ k) (hu : ‖u‖ < 1)
    (hcap : ‖1 - u‖ ≤ (3 * k * (k - 1))⁻¹) :
    0 ≤ ((1 - u)⁻¹).re ∧ 3 * k * (k - 1) ≤ ‖(1 - u)⁻¹‖ := by
  have hreal : 0 < (1 - u).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm u]
  have hn : (1 - u : ℂ) ≠ 0 := by
    intro he
    rw [he] at hreal
    simp at hreal
  have hd : 0 < ‖1 - u‖ := norm_pos_iff.mpr hn
  have hp : 0 < 3 * k * (k - 1) := by
    have : 0 < k - 1 := by linarith
    positivity
  constructor
  · rw [Complex.inv_re]
    exact div_nonneg hreal.le (Complex.normSq_nonneg _)
  · rw [norm_inv]
    rw [← one_div] at hcap ⊢
    apply (le_div_iff₀ hd).2
    simpa [mul_comm] using (le_div_iff₀ hp).1 hcap

theorem squareCapTerminal (k : ℕ) (hk : 2 ≤ k) (u : ℂ) (hu : ‖u‖ < 1)
    (hcap : ‖1 - u‖ ≤ (3 * (k : ℝ) * ((k : ℝ) - 1))⁻¹)
    (q : ℕ → ℕ → ℂ) (first : ∀ i, q i 0 = 1)
    (outside : ∀ i d, i < d → q i d = 0)
    (row : ∀ i d : ℕ, i + 1 ≤ k - 1 → d + 1 ≤ i + 1 →
      squareHold k (i + 1 : ℕ) (d + 1 : ℕ) (1 - u)⁻¹ * q (i + 1) (d + 1) =
      q i (d + 1) + squareInjection k (i + 1 : ℕ) (d + 1 : ℕ) * q (i + 1) d) :
    (1 : ℂ) + tailSum (q (k - 1)) (k - 1) ≠ 0 := by
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hw, hbig⟩ := capCoordinates hkr hu hcap
  apply terminalNonzero (k - 1) q
    (fun i d => squareHold k (i + 1 : ℕ) (d + 1 : ℕ) (1 - u)⁻¹)
    (fun i d => squareInjection k (i + 1 : ℕ) (d + 1 : ℕ)) first outside
  intro i d hi hdi
  have hd : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d + 1)
  have hir : ((d + 1 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hdi
  have hlast : ((i + 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by
    exact_mod_cast (by omega : (i + 1) + 1 ≤ k)
  obtain ⟨hx, hy⟩ := squareBounds (1 - u)⁻¹ hd hir hlast hw hbig
  exact ⟨hx, hy, row i d hi hdi⟩

end WastlundSquareQueue
