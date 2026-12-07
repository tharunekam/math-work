import Mathlib

open Set Metric
namespace W57.ShortEdges

private theorem dist_sq (p q : ℂ) :
    dist p q ^ 2 = (p.re-q.re)^2 + (p.im-q.im)^2 := by
  rw [Complex.dist_eq_re_im,Real.sq_sqrt (by positivity)]

private theorem segment_lower {a b x z : ℂ} {k : ℝ} (hx : x ∈ segment ℝ a b)
    (ha : k ≤ dist a z^2) (hb : k ≤ dist b z^2) :
    k-dist a b^2/4 ≤ dist x z^2 := by
  obtain ⟨t,⟨ht0,ht1⟩,rfl⟩ := (segment_eq_image_lineMap ℝ a b ▸ hx :)
  have variance : (1-t)*dist a z^2+t*dist b z^2 =
      dist (AffineMap.lineMap a b t) z^2+t*(1-t)*dist a b^2 := by
    simp only [dist_sq,AffineMap.lineMap_apply_module',Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    ring
  have h₁ := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr ha)
  have h₂ := mul_nonneg ht0 (sub_nonneg.mpr hb)
  have h₃ := mul_nonneg (sq_nonneg (t-1/2)) (sq_nonneg (dist a b))
  nlinarith only [variance,h₁,h₂,h₃]

/-- Segments with four separated endpoints cannot intersect if the sum of
their squared lengths is less than four. In particular neither can cross the
other when both lengths are strictly less than √2. -/
theorem disjoint_segments {a b c d : ℂ} (h : dist a b^2+dist c d^2<4)
    (hac : 1 ≤ dist a c) (had : 1 ≤ dist a d) (hbc : 1 ≤ dist b c) (hbd : 1 ≤ dist b d) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have sq {p q : ℂ} (hs : 1 ≤ dist p q) : 1 ≤ dist p q^2 := by
    nlinarith only [hs,sq_nonneg (dist p q-1)]
  apply Set.disjoint_left.mpr
  intro x hab hcd
  have hc := segment_lower hab (sq hac) (sq hbc)
  have hd := segment_lower hab (sq had) (sq hbd)
  rw [dist_comm x c] at hc
  rw [dist_comm x d] at hd
  have hh := segment_lower hcd hc hd
  rw [dist_self] at hh
  linarith

/-- A third separated point cannot lie on a segment shorter than two. -/
theorem no_third {a b z : ℂ} (hab : dist a b < 2) (haz : 1 ≤ dist a z)
    (hzb : 1 ≤ dist z b) : z ∉ segment ℝ a b := by
  intro hz
  linarith only [dist_add_dist_of_mem_segment hz,hab,haz,hzb]

private theorem mem_of_ray {a b d : ℂ} {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (hts : t ≤ s)
    (he : t • (b-a) = s • (d-a)) : d ∈ segment ℝ a b := by
  rw [segment_eq_image_lineMap]
  refine ⟨t/s,⟨div_nonneg ht hs.le,(div_le_one hs).mpr hts⟩,?_⟩
  rw [AffineMap.lineMap_apply_module']
  have hvec : (t/s) • (b-a)=d-a := by
    apply smul_right_injective ℂ hs.ne'
    change s • ((t/s) • (b-a)) = s • (d-a)
    rw [smul_smul,show s*(t/s)=t by field_simp,he]
  rw [hvec]
  abel

/-- Two distinct short edges incident to the same vertex meet only at that vertex. -/
theorem common_vertex {a b d z : ℂ} (hab : 1 ≤ dist a b) (had : 1 ≤ dist a d)
    (hbd : 1 ≤ dist b d) (hab' : dist a b < 2) (had' : dist a d < 2)
    (hz : z ∈ segment ℝ a b) (hz' : z ∈ segment ℝ a d) : z=a := by
  obtain ⟨t,⟨ht,_⟩,htz⟩ := (segment_eq_image_lineMap ℝ a b ▸ hz :)
  obtain ⟨s,⟨hs,_⟩,hsz⟩ := (segment_eq_image_lineMap ℝ a d ▸ hz' :)
  rw [AffineMap.lineMap_apply_module'] at htz hsz
  by_cases hzero : z=a
  · exact hzero
  have ht' : 0 < t := lt_of_le_of_ne ht (fun h => hzero (by simpa [← h] using htz.symm))
  have hs' : 0 < s := lt_of_le_of_ne hs (fun h => hzero (by simpa [← h] using hsz.symm))
  have he := add_right_cancel (htz.trans hsz.symm)
  rcases le_total t s with h | h
  · exact False.elim (no_third hab' had (by rwa [dist_comm]) (mem_of_ray ht hs' h he))
  · exact False.elim (no_third had' hab hbd (mem_of_ray hs ht' h he.symm))

#print axioms disjoint_segments
#print axioms no_third
#print axioms common_vertex

end W57.ShortEdges
