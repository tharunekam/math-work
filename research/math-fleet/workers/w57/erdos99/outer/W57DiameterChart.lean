import Mathlib

open Set Metric
namespace W57.DiameterChart

private theorem dist_sq (p q : ℂ) :
    dist p q ^ 2 = (p.re-q.re)^2 + (p.im-q.im)^2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- The lens of the two endpoint disks has horizontal projections in [0,D];
each of its two endpoint fibers is a singleton. -/
theorem lens_projection {D : ℝ} (hD : 0 < D) {z : ℂ}
    (ha : dist z 0 ≤ D) (hb : dist z (D:ℂ) ≤ D) :
    0 ≤ z.re ∧ z.re ≤ D ∧ (z.re = 0 → z = 0) ∧ (z.re = D → z = (D:ℂ)) := by
  have h₁ := (sq_le_sq₀ dist_nonneg hD.le).2 ha
  have h₂ := (sq_le_sq₀ dist_nonneg hD.le).2 hb
  simp only [dist_sq, Complex.zero_re, Complex.zero_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero] at h₁ h₂
  have hl : 0 ≤ z.re := by
    by_contra! hn
    nlinarith [sq_nonneg z.im, sq_nonneg z.re, mul_neg_of_pos_of_neg hD hn]
  have hr : z.re ≤ D := by
    by_contra! hn
    nlinarith [sq_nonneg z.im, mul_pos (sub_pos.mpr hn) (show 0 < z.re+D by linarith)]
  refine ⟨hl,hr,?_,?_⟩
  · intro h
    apply Complex.ext h
    rw [h] at h₂
    change z.im = 0
    nlinarith [sq_nonneg z.im]
  · intro h
    apply Complex.ext h
    rw [h] at h₁
    change z.im = 0
    nlinarith [sq_nonneg z.im]

/-- Neither endpoint of a realized positive diameter is interior. -/
theorem endpoints_boundary {K : Set ℂ} {D : ℝ} (hD : 0 < D)
    (hz : (0:ℂ) ∈ K) (hd : (D:ℂ) ∈ K)
    (hwidth : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) :
    (0:ℂ) ∉ interior K ∧ (D:ℂ) ∉ interior K := by
  have projection (z : ℂ) (h : z ∈ K) := lens_projection hD (hwidth z h 0 hz) (hwidth z h D hd)
  constructor
  · intro h
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hneg : ((-(r/2):ℝ):ℂ) ∈ ball 0 r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, abs_of_pos (by positivity)]
      linarith
    have hp := (projection _ (hs hneg)).1
    change 0 ≤ -(r/2) at hp
    linarith
  · intro h
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hpos : ((D+r/2:ℝ):ℂ) ∈ ball (D:ℂ) r := by
      rw [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show D+r/2-D=r/2 by ring,abs_of_pos (by positivity)]
      linarith
    have hp := (projection _ (hs hpos)).2.1
    change D+r/2 ≤ D at hp
    linarith

/-- The standard vertical direction does not change the real coordinate. -/
theorem shift (z : ℂ) (t : ℝ) : z+t • Complex.I = ⟨z.re,z.im+t⟩ := by
  apply Complex.ext <;> simp [Complex.real_smul]

/-- Normalize the directed diameter by a distance-preserving plane similarity. -/
theorem normalized_chart (a b : ℂ) (hab : a ≠ b) :
    ∃ f : ℂ → ℂ, f a = 0 ∧ f b = (dist a b:ℝ) ∧ ∀ x y, dist (f x) (f y) = dist x y := by
  let u : ℂ := (‖b-a‖:ℝ) / (b-a)
  have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hu : ‖u‖ = 1 := by
    simp [u, norm_div, norm_ne_zero_iff.mpr hn]
  refine ⟨fun x => u*(x-a),by simp,?_,?_⟩
  · change ((‖b-a‖:ℝ):ℂ)/(b-a)*(b-a) = ((dist a b:ℝ):ℂ)
    rw [div_mul_cancel₀ _ hn,dist_comm a b,dist_eq_norm]
  · intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, show x-a-(y-a)=x-y by abel,norm_mul,hu,one_mul]

#print axioms lens_projection
#print axioms endpoints_boundary
#print axioms normalized_chart

end W57.DiameterChart
