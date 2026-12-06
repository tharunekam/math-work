import Mathlib

namespace W57.TubeProjection

open ComplexConjugate

private theorem norm_coords (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The real coordinate of a starting point lies in an interval of length 3Dη,
provided the prescribed displacement has already been rotated to the positive real axis. -/
theorem strip {z : ℂ} {m D η : ℝ} (hD : 1 ≤ D) (hm : 3/4 ≤ m) (hm' : m ≤ D/4)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hz : ‖z‖ = D)
    (hdefect : |‖z + (m : ℂ)‖ - D| ≤ η) :
    |z.re + m/2| ≤ (3/2)*D*η ∧ |z.re| ≤ D/2 := by
  have h₁ := norm_coords (z + (m : ℂ))
  have h₂ := norm_coords z
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at h₁
  rw [hz] at h₂
  have hdiff : (‖z + (m : ℂ)‖ - D) * (‖z + (m : ℂ)‖ + D) = 2*m*(z.re+m/2) := by
    nlinarith only [h₁,h₂]
  have hp := (abs_le.mp hdefect).2
  have hb : ‖z + (m : ℂ)‖ + D ≤ 2*D+η := by linarith
  have hnn : 0 ≤ ‖z + (m : ℂ)‖ + D := by linarith [norm_nonneg (z+(m:ℂ))]
  have hstrip : 2*m*|z.re+m/2| ≤ η*(2*D+η) := by
    have hmul := mul_le_mul hdefect hb hnn hη
    calc
      _ = |2*m*(z.re+m/2)| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*m by linarith)]
      _ = |‖z+(m:ℂ)‖-D| * (‖z+(m:ℂ)‖+D) := by rw [← hdiff, abs_mul, abs_of_nonneg hnn]
      _ ≤ _ := hmul
  have hlo := mul_le_mul_of_nonneg_right (show (3/2:ℝ) ≤ 2*m by linarith) (abs_nonneg (z.re+m/2))
  have hhi := mul_le_mul_of_nonneg_left (show 2*D+η ≤ (9/4)*D by linarith) hη
  have hcenter : |z.re + m/2| ≤ (3/2)*D*η := by nlinarith only [hlo,hstrip,hhi]
  have hwidth := mul_le_mul_of_nonneg_left hη' (show 0 ≤ (3/2)*D by linarith)
  obtain ⟨ha,hb'⟩ := abs_le.mp hcenter
  exact ⟨hcenter, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem im_lower {z : ℂ} {D : ℝ} (hD : 0 ≤ D) (hz : ‖z‖ = D) (hx : |z.re| ≤ D/2) :
    D/2 ≤ |z.im| := by
  have hs := norm_coords z
  rw [hz] at hs
  have hr := (sq_le_sq₀ (abs_nonneg z.re) (by positivity : 0 ≤ D/2)).2 hx
  rw [sq_abs] at hr
  by_contra! h
  have hi := (sq_lt_sq₀ (abs_nonneg z.im) (by positivity : 0 ≤ D/2)).2 h
  rw [sq_abs] at hi
  nlinarith only [hs,hr,hi,sq_nonneg D]

/-- On either half of a circle, away from the real-axis extrema, real
projection controls the full distance with an absolute Lipschitz constant. -/
theorem dist_le_two_projection {z w : ℂ} {D : ℝ} (hD : 0 < D)
    (hz : ‖z‖ = D) (hw : ‖w‖ = D) (hzu : |z.re| ≤ D/2) (hwu : |w.re| ≤ D/2)
    (hside : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)) :
    dist z w ≤ 2*|z.re-w.re| := by
  have hsv := im_lower hD.le hz hzu
  have htv := im_lower hD.le hw hwu
  have hsumv : D ≤ |z.im + w.im| := by
    rcases hside with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [abs_of_nonneg ha] at hsv
      rw [abs_of_nonneg hb] at htv
      rw [abs_of_nonneg (add_nonneg ha hb)]
      linarith
    · rw [abs_of_nonpos ha] at hsv
      rw [abs_of_nonpos hb] at htv
      rw [abs_of_nonpos (add_nonpos ha hb)]
      linarith
  have hsumu : |z.re+w.re| ≤ D := (abs_add_le _ _).trans (by linarith)
  have h₁ := norm_coords z
  have h₂ := norm_coords w
  rw [hz] at h₁
  rw [hw] at h₂
  have he : (z.im-w.im)*(z.im+w.im) = -((z.re-w.re)*(z.re+w.re)) := by
    nlinarith only [h₁,h₂]
  have he' : |z.im-w.im| * |z.im+w.im| = |z.re-w.re| * |z.re+w.re| := by
    rw [← abs_mul, ← abs_mul, he, abs_neg]
  have him : |z.im-w.im| ≤ |z.re-w.re| := by
    by_contra! h
    have hstrict := mul_lt_mul_of_pos_right h hD
    have hlo := mul_le_mul_of_nonneg_left hsumv (abs_nonneg (z.im-w.im))
    have hhi := mul_le_mul_of_nonneg_left hsumu (abs_nonneg (z.re-w.re))
    linarith only [hstrict, hlo, hhi, he']
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2*|z.re-w.re|)).mp
  have hisq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 him
  rw [sq_abs, sq_abs] at hisq
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), mul_pow, sq_abs]
  nlinarith only [hisq, sq_nonneg (z.re-w.re)]

/-- Rotation taking t to the positive real length of t. -/
noncomputable def turn (t z : ℂ) : ℂ := z * (conj t / (‖t‖ : ℂ))

theorem norm_turn {t : ℂ} (ht : t ≠ 0) (z : ℂ) : ‖turn t z‖ = ‖z‖ := by
  simp only [turn, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg t), div_self (norm_ne_zero_iff.mpr ht), mul_one]

theorem turn_self {t : ℂ} (ht : t ≠ 0) : turn t t = (‖t‖ : ℂ) := by
  have hn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ht)
  rw [turn, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

theorem dist_turn {t : ℂ} (ht : t ≠ 0) (x y : ℂ) : dist (turn t x) (turn t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, show turn t x - turn t y = turn t (x-y) by
    simp only [turn, sub_mul], norm_turn ht]

/-- Approximate circle chords with a nonzero step of length at least one
give the strip bounds in normalized coordinates. -/
theorem strip_of_step {t x y : ℂ} {D L η : ℝ} (hD : 4*(L+1) ≤ D)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hx : ‖x‖ = D) (hy : ‖y‖ = D)
    (hlo : 1 ≤ ‖y-x‖) (hhi : ‖y-x‖ ≤ L) (herr : ‖(y-x)-t‖ ≤ η) :
    t ≠ 0 ∧ |(turn t x).re + ‖t‖/2| ≤ (3/2)*D*η ∧ |(turn t x).re| ≤ D/2 := by
  have hmt : |‖y-x‖-‖t‖| ≤ η := (abs_norm_sub_norm_le (y-x) t).trans herr
  obtain ⟨ha,hb⟩ := abs_le.mp hmt
  have hm : (3/4 : ℝ) ≤ ‖t‖ := by linarith
  have hm' : ‖t‖ ≤ D/4 := by linarith
  have ht : t ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖t‖)
  have hn : ‖turn t x‖ = D := (norm_turn ht x).trans hx
  have hdefect : |‖turn t x + (‖t‖ : ℂ)‖ - D| ≤ η := by
    rw [← turn_self ht, show turn t x + turn t t = turn t (x+t) by simp only [turn, add_mul],
      norm_turn ht, ← hy]
    apply (abs_norm_sub_norm_le (x+t) y).trans
    rw [show x+t-y = -((y-x)-t) by abel, norm_neg]
    exact herr
  exact ⟨ht, strip (by linarith) hm hm' hη hη' hn hdefect⟩

end W57.TubeProjection

#print axioms W57.TubeProjection.strip_of_step
