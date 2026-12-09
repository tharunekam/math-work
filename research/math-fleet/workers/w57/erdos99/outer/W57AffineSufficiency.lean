import W57AffineMoment

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.AffineMoment

/-- Normalized squared stretch of a real-linear map is affine in the doubled direction. -/
private noncomputable def score (p q : ℂ) : ℂ →ₗ[ℝ] ℝ where
  toFun z := ((Complex.normSq p-Complex.normSq q)/2)*z.re+(p.re*q.re+p.im*q.im)*z.im
  map_add' x y := by simp only [Complex.add_re,Complex.add_im]; ring
  map_smul' x y := by
    simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
    <;> ring

private theorem image_coordinates (L : ℂ →ₗ[ℝ] ℂ) (z : ℂ) :
    L z = ⟨z.re*(L 1).re+z.im*(L Complex.I).re,z.re*(L 1).im+z.im*(L Complex.I).im⟩ := by
  have he : z.re • (1:ℂ)+z.im • Complex.I=z := by
    apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  have hl := congrArg L he.symm
  rw [map_add,map_smul,map_smul] at hl
  rw [hl]
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]

private theorem stretch (L : ℂ →ₗ[ℝ] ℂ) {z : ℂ} (hz : z ≠ 0) :
    Complex.normSq (L z) = Complex.normSq z*
      ((Complex.normSq (L 1)+Complex.normSq (L Complex.I))/2+score (L 1) (L Complex.I) (moment z)) := by
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.mpr hz).ne'
  rw [image_coordinates L z]
  change Complex.normSq _ = Complex.normSq z*((Complex.normSq (L 1)+Complex.normSq (L Complex.I))/2+
    (((Complex.normSq (L 1)-Complex.normSq (L Complex.I))/2)*((z.re^2-z.im^2)/Complex.normSq z)+
    ((L 1).re*(L Complex.I).re+(L 1).im*(L Complex.I).im)*(2*z.re*z.im/Complex.normSq z)))
  field_simp [hn]
  simp only [Complex.normSq_apply]
  ring

private theorem ordered_scores {U T : Finset ℂ} (f : ℂ →ₗ[ℝ] ℝ)
    (hU : U.Nonempty) (hT : T.Nonempty)
    (h : (convexHull ℝ (U : Set ℂ) ∩ convexHull ℝ (T : Set ℂ)).Nonempty) :
    ∃ u ∈ U, ∃ t ∈ T, f u ≤ f t := by
  obtain ⟨u,hu,umin⟩ := U.exists_min_image f hU
  obtain ⟨t,ht,tmax⟩ := T.exists_max_image f hT
  obtain ⟨w,hwu,hwt⟩ := h
  have h₁ : convexHull ℝ (U : Set ℂ) ⊆ {z | f u ≤ f z} :=
    convexHull_min (fun z hz => umin z hz) (convex_halfSpace_ge f.isLinear (f u))
  have h₂ : convexHull ℝ (T : Set ℂ) ⊆ {z | f z ≤ f t} :=
    convexHull_min (fun z hz => tmax z hz) (convex_halfSpace_le f.isLinear (f t))
  exact ⟨u,hu,t,ht,(h₁ hwu).trans (h₂ hwt)⟩

private theorem mem_momentsAt {A : Finset ℝ²} {r : ℝ} {m : ℂ} :
    m ∈ momentsAt A r ↔ ∃ p ∈ A, ∃ q ∈ A, dist p q=r ∧
      moment (Complex.orthonormalBasisOneI.repr.symm (p-q))=m := by
  constructor
  · intro h
    obtain ⟨⟨p,q⟩,hpq,heq⟩ := Finset.mem_image.mp h
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp h
    exact ⟨p,hp,q,hq,h',heq⟩
  · rintro ⟨p,hp,q,hq,h,rfl⟩
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,h⟩,rfl⟩

/-- When the moment hulls meet, every linear image whose pair distances
lie in [lo,hi] satisfies D*lo ≤ hi. Translation of the image has no effect. -/
theorem affine_image_bound {A : Finset ℝ²} (ha : Erdos99.HasMinDist1 A)
    (hh : (convexHull ℝ (momentsAt A 1 : Set ℂ) ∩
      convexHull ℝ (momentsAt A (diam (A : Set ℝ²)) : Set ℂ)).Nonempty)
    (L : ℂ →ₗ[ℝ] ℂ) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hpair : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      lo ≤ ‖L (Complex.orthonormalBasisOneI.repr.symm (p-q))‖ ∧
        ‖L (Complex.orthonormalBasisOneI.repr.symm (p-q))‖ ≤ hi) :
    diam (A : Set ℝ²)*lo ≤ hi := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  let D := diam (A : Set ℝ²)
  have znorm (p q : ℝ²) : ‖e (p-q)‖ = dist p q := by rw [e.norm_map,dist_eq_norm]
  obtain ⟨x,hx,y,hy,hxy⟩ := ha.2
  have hD : 0 < D := by
    have ht := dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    change 0 < diam (A : Set ℝ²)
    linarith only [ht,hxy]
  obtain ⟨d,hd,d',hd',hed⟩ := OMA.R_Erdos99_erdos_99_R2.exists_dist_eq_diam A ⟨x,hx⟩
  have h1 : (momentsAt A 1).Nonempty :=
    ⟨_,mem_momentsAt.mpr ⟨x,hx,y,hy,hxy,rfl⟩⟩
  have h2 : (momentsAt A D).Nonempty :=
    ⟨_,mem_momentsAt.mpr ⟨d,hd,d',hd',hed,rfl⟩⟩
  obtain ⟨u,hu,t,ht,hord⟩ := ordered_scores (score (L 1) (L Complex.I)) h1 h2 hh
  obtain ⟨a,haA,b,hbA,hab,rfl⟩ := mem_momentsAt.mp hu
  obtain ⟨p,hpA,q,hqA,hpq,rfl⟩ := mem_momentsAt.mp ht
  let z := e (a-b)
  let w := e (p-q)
  have hab' : a ≠ b := by rintro rfl; simp at hab
  have hpq' : p ≠ q := by rintro rfl; rw [dist_self] at hpq; exact hD.ne' hpq.symm
  have hz : z ≠ 0 := by
    intro h
    change e (a-b)=0 at h
    exact hab' (sub_eq_zero.mp (e.injective (h.trans (map_zero e).symm)))
  have hw : w ≠ 0 := by
    intro h
    change e (p-q)=0 at h
    exact hpq' (sub_eq_zero.mp (e.injective (h.trans (map_zero e).symm)))
  have hzn : Complex.normSq z=1 := by rw [Complex.normSq_eq_norm_sq,znorm,hab,one_pow]
  have hwn : Complex.normSq w=D^2 := by rw [Complex.normSq_eq_norm_sq,znorm,hpq]
  have hs := stretch L hz
  have hs' := stretch L hw
  rw [hzn,one_mul,Complex.normSq_eq_norm_sq] at hs
  rw [hwn,Complex.normSq_eq_norm_sq] at hs'
  have hratio : D^2*‖L z‖^2 ≤ ‖L w‖^2 := by
    rw [hs,hs']
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    change _ + score (L 1) (L Complex.I) (moment z) ≤ _ + score (L 1) (L Complex.I) (moment w)
    change score (L 1) (L Complex.I) (moment z) ≤ score (L 1) (L Complex.I) (moment w) at hord
    linarith only [hord]
  have hl : lo ≤ ‖L z‖ := (hpair a haA b hbA hab').1
  have hupp : ‖L w‖ ≤ hi := (hpair p hpA q hqA hpq').2
  have hm : (D*‖L z‖)^2 ≤ ‖L w‖^2 := by simpa only [mul_pow] using hratio
  exact (mul_le_mul_of_nonneg_left hl hD.le).trans
    (((sq_le_sq₀ (mul_nonneg hD.le (norm_nonneg _)) (norm_nonneg _)).mp hm).trans hupp)

#print axioms affine_image_bound

end W57.AffineMoment
