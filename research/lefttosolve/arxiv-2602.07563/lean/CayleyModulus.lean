import Mathlib

noncomputable section
open scoped BigOperators

namespace WastlundCayleyModulus

/-- A finite point of the closed right half-plane represents every point
of the normalized closed disk other than its distinguished real endpoint. -/
theorem chart {w : ℂ} (hw : ‖w‖ ≤ 1) (hne : w ≠ 1) :
    ∃ s : ℂ, 0 ≤ s.re ∧ s+1 ≠ 0 ∧ w*(s+1) = s-1 := by
  have hn : 1-w ≠ 0 := sub_ne_zero.mpr hne.symm
  have hd : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr hn
  have hw' : Complex.normSq w ≤ 1 := by
    rw [← Complex.sq_norm]
    simpa using pow_le_pow_left₀ (norm_nonneg w) hw 2
  have hr : (1/2 : ℝ) ≤ ((1-w)⁻¹).re := by
    rw [Complex.inv_re, le_div_iff₀ hd]
    rw [Complex.normSq_apply] at hw'
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    nlinarith
  let s : ℂ := 2*(1-w)⁻¹-1
  refine ⟨s,?_,?_,?_⟩
  · change 0 ≤ (2*(1-w)⁻¹-1 : ℂ).re
    rw [two_mul, Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith only [hr]
  · change 2*(1-w)⁻¹-1+1 ≠ 0
    rw [sub_add_cancel]
    exact mul_ne_zero (by norm_num) (inv_ne_zero hn)
  · dsimp [s]
    field_simp [hn] <;> ring

/-- Test a cleared polynomial identity using nonnegative monomial weights
in the two dimension offsets, the real part and the squared imaginary part.
An actually positive weighted term rules out the zero polynomial value. -/
theorem gram_pos {ι : Type*} [Fintype ι] (c : ι → ℝ) (A B C D : ι → ℕ)
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (s V : ℂ) (hs : 0 ≤ s.re)
    (hc : ∀ i, 0 ≤ c i) (hstrict : ∃ i, 0 < c i ∧ A i=0 ∧ B i=0 ∧ C i=0 ∧ D i=0)
    (hgram : Complex.normSq V = ∑ i, c i*M^A i*N^B i*s.re^C i*(s.im^2)^D i) :
    V ≠ 0 := by
  have pos : 0 < Complex.normSq V := by
    rw [hgram]
    apply Finset.sum_pos' (fun i _ => mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (hc i) (pow_nonneg hM _)) (pow_nonneg hN _))
      (pow_nonneg hs _)) (pow_nonneg (sq_nonneg _) _))
    obtain ⟨i,hi,a,b,c',d⟩ := hstrict
    exact ⟨i,Finset.mem_univ i,by simpa only [a,b,c',d,pow_zero,mul_one] using hi⟩
  exact Complex.normSq_pos.mp pos

/-- No winding number or continuity-of-roots argument is needed once the
cleared Cayley expression has a positive Gram certificate on the half-plane. -/
theorem disc {r : ℝ} (hr : 0 < r) (P : ℂ → ℂ) (d : ℕ)
    (cert : ∀ s : ℂ, 0 ≤ s.re → s+1 ≠ 0 →
      (s+1)^d * P ((r:ℂ)*(s-1)/(s+1)) ≠ 0)
    {u : ℂ} (hu : ‖u‖ ≤ r) (hne : u ≠ (r:ℂ)) : P u ≠ 0 := by
  let w : ℂ := u/(r:ℂ)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hw : ‖w‖ ≤ 1 := by
    change ‖u/(r:ℂ)‖ ≤ 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,div_le_one hr]
    exact hu
  have hn : w ≠ 1 := by
    intro h
    apply hne
    simpa only [one_mul] using (div_eq_iff hr').mp h
  obtain ⟨s,hs,hd,h⟩ := chart hw hn
  have he : (r:ℂ)*(s-1)/(s+1)=u := by
    apply (div_eq_iff hd).mpr
    rw [← h]
    dsimp [w]
    field_simp [hr'] <;> ring
  intro hz
  apply cert s hs hd
  rw [he,hz,mul_zero]

end WastlundCayleyModulus
