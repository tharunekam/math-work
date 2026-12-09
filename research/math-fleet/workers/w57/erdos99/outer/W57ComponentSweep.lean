import Mathlib

open Set Metric

namespace W57.ComponentSweep

private theorem dist_sq_coordinates (p q : ℂ) :
    dist p q ^ 2 = (p.re-q.re)^2 + (p.im-q.im)^2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

private theorem variance {a b z : ℂ} (t : ℝ) :
    (1-t)*dist a z^2+t*dist b z^2 =
      dist (AffineMap.lineMap a b t) z^2+t*(1-t)*dist a b^2 := by
  simp only [dist_sq_coordinates, AffineMap.lineMap_apply_module', Complex.real_smul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- Barycentric interpolation of squared distances along a segment of length at most one. -/
theorem segment_distance_lower {a b x z : ℂ} {k : ℝ}
    (hx : x ∈ segment ℝ a b) (hunit : dist a b ≤ 1)
    (ha : k ≤ dist a z^2) (hb : k ≤ dist b z^2) : k-1/4 ≤ dist x z^2 := by
  obtain ⟨t, ⟨ht0,ht1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ a b ▸ hx :)
  have hu : dist a b^2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (show 0 ≤ dist a b from dist_nonneg) (zero_le_one : (0:ℝ) ≤ 1)).mpr hunit
  have hwa := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha)
  have hwb := mul_nonneg ht0 (sub_nonneg.mpr hb)
  have hcap := mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hu)
  nlinarith only [variance (a := a) (b := b) (z := z) t, hwa,hwb,hcap,sq_nonneg (t-1/2)]

/-- Drawings of distinct separated unit components have squared distance at least one half. -/
theorem separated_segments_gap {a b c d x y : ℂ} (hab : dist a b ≤ 1)
    (hcd : dist c d ≤ 1) (hx : x ∈ segment ℝ a b) (hy : y ∈ segment ℝ c d)
    (hac : 1 ≤ dist a c) (had : 1 ≤ dist a d) (hbc : 1 ≤ dist b c)
    (hbd : 1 ≤ dist b d) : 1/2 ≤ dist x y^2 := by
  have hs {p q : ℂ} (h : 1 ≤ dist p q) : 1 ≤ dist p q^2 := by
    nlinarith only [h,sq_nonneg (dist p q-1)]
  have hc := segment_distance_lower hx hab (hs hac) (hs hbc)
  have hd := segment_distance_lower hx hab (hs had) (hs hbd)
  rw [dist_comm x c] at hc
  rw [dist_comm x d] at hd
  have h := segment_distance_lower hy hcd hc hd
  rw [dist_comm y x] at h
  linarith only [h]

/-- Contact of two unit segments, including singleton segments, forces a strict site overlap. -/
theorem intersection_forces_overlap {a b c d x : ℂ} (hab : dist a b ≤ 1)
    (hcd : dist c d ≤ 1) (hx : x ∈ segment ℝ a b) (hy : x ∈ segment ℝ c d) :
    dist a c < 1 ∨ dist a d < 1 ∨ dist b c < 1 ∨ dist b d < 1 := by
  by_contra! h
  obtain ⟨hac,had,hbc,hbd⟩ := h
  have hg := separated_segments_gap hab hcd hx hy hac had hbc hbd
  norm_num at hg

/-- The entire interval of simultaneous vertical translations for a finite collection of
nonempty sections. Both boundary contacts are attained; strictly intermediate motions place
every moving site strictly between its given section endpoints. -/
theorem finite_sweep_extrema {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (l u y : ι → ℝ) (hstart : ∀ i ∈ S, l i ≤ y i ∧ y i ≤ u i) :
    ∃ lo hi : ℝ, lo ≤ 0 ∧ 0 ≤ hi ∧
      (∀ t : ℝ, (∀ i ∈ S, l i ≤ y i+t ∧ y i+t ≤ u i) ↔ lo ≤ t ∧ t ≤ hi) ∧
      (∃ i ∈ S, y i+lo=l i) ∧ (∃ j ∈ S, y j+hi=u j) ∧
      ∀ t : ℝ, lo<t → t<hi → ∀ i ∈ S, l i < y i+t ∧ y i+t < u i := by
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun i => l i-y i) hS
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image (fun i => u i-y i) hS
  refine ⟨l i-y i,u j-y j,sub_nonpos.mpr (hstart i hi).1,
    sub_nonneg.mpr (hstart j hj).2,?_,⟨i,hi,by ring⟩,⟨j,hj,by ring⟩,?_⟩
  · intro t
    constructor
    · intro h
      exact ⟨by linarith only [(h i hi).1],by linarith only [(h j hj).2]⟩
    · rintro ⟨hl,hu⟩ v hv
      exact ⟨by linarith only [hmax v hv,hl],by linarith only [hmin v hv,hu]⟩
  · intro t hl hu v hv
    exact ⟨by linarith only [hmax v hv,hl],by linarith only [hmin v hv,hu]⟩

#print axioms separated_segments_gap
#print axioms intersection_forces_overlap
#print axioms finite_sweep_extrema

end W57.ComponentSweep
