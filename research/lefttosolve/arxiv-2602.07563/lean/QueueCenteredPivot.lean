import QueuePivotRatio

noncomputable section
namespace WastlundQueueCenteredPivot

def den (t y : ℝ) (x : ℂ) : ℂ := ((1-y:ℝ):ℂ)*x+((y*(1-t):ℝ):ℂ)
def T (t y : ℝ) (x : ℂ) : ℂ := x/den t y x
def A (t y : ℝ) (x : ℂ) : ℂ := ((1-y:ℝ):ℂ)*T t y x

theorem den_ne {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) : den t y x ≠ 0 := by
  have hre : (den t y x).re = (1-y)*x.re+y*(1-t) := by
    simp [den,Complex.add_re,Complex.mul_re]
  have hp : 0 < (den t y x).re := by
    rw [hre]
    rcases hy1.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hx)
        (mul_nonneg hy (sub_nonneg.mpr ht.le))
    · subst y
      simpa using sub_pos.mpr ht
  intro he
  simp [he] at hp

/-- The actual affine pivot lies in the disk centered at one of radius one.
The reciprocal lower bound controls arbitrary tangential approach. -/
theorem disk_geometry (a : ℝ) (u : ℂ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : ‖u‖ < 1) :
    0 < (1-(a:ℂ)*u).re ∧ 1/2 ≤ ((1-(a:ℂ)*u)⁻¹).re := by
  let w : ℂ := (a:ℂ)*u
  have hw : ‖w‖ < 1 := by
    rw [show ‖w‖=a*‖u‖ by simp [w,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha1).trans_lt hu
  have hp : 0 < (1-w).re := by
    simp only [Complex.sub_re,Complex.one_re]
    linarith only [Complex.re_le_norm w,hw]
  have hn : 1-w ≠ 0 := by intro he; simp [he] at hp
  have he : Complex.normSq (1-w) = 1-2*w.re+‖w‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] <;> ring
  refine ⟨hp,?_⟩
  change 1/2 ≤ ((1-w)⁻¹).re
  rw [Complex.inv_re,le_div_iff₀ (Complex.normSq_pos.mpr hn),he,Complex.sub_re,Complex.one_re]
  nlinarith only [(sq_le_sq₀ (norm_nonneg w) zero_le_one).mpr hw.le]

/-- Uniform norm and contraction bounds on the whole normalized disk. -/
theorem bounds {t y : ℝ} {x : ℂ} (ht : t ≤ 1/30) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) (hi : 1/2 ≤ (x⁻¹).re) :
    ‖T t y x‖ ≤ 3 ∧ y ≤ 3*(1-‖A t y x‖) := by
  let N : ℂ := ((1-y:ℝ):ℂ)+((y*(1-t):ℝ):ℂ)*x⁻¹
  have hnre : N.re = 1-y+y*(1-t)*(x⁻¹).re := by
    simp [N,Complex.add_re,Complex.mul_re]
  have hN : 1-2*y/3 ≤ ‖N‖ := by
    apply le_trans _ (Complex.re_le_norm N)
    rw [hnre]
    have he := mul_le_mul_of_nonneg_left hi (mul_nonneg hy (by linarith : 0 ≤ 1-t))
    nlinarith only [he,mul_nonneg hy (by linarith : 0 ≤ 1/3-t)]
  have hp : 0 < ‖N‖ := by linarith
  have hn : N ≠ 0 := norm_pos_iff.mp hp
  have hx' : x ≠ 0 := by intro he; simp [he] at hx
  have hden : den t y x = x*N := by
    unfold den
    dsimp [N]
    field_simp [hx'] <;> ring
  have hT : T t y x = N⁻¹ := by
    rw [T,hden]
    field_simp [hx',hn]
  have htN : ‖T t y x‖ = 1/‖N‖ := by rw [hT,norm_inv,one_div]
  have haN : ‖A t y x‖ = (1-y)/‖N‖ := by
    rw [A,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy1),htN]
    ring
  rw [htN,haN]
  refine ⟨(div_le_iff₀ hp).mpr (by linarith),?_⟩
  have hcon : (1-y)/‖N‖ ≤ 1-y/3 := by
    apply (div_le_iff₀ hp).mpr
    have he := mul_le_mul_of_nonneg_left hN (by linarith : 0 ≤ 1-y/3)
    nlinarith only [he,sq_nonneg y]
  linarith

theorem disk_bounds {t y a : ℝ} {u : ℂ} (ht : t ≤ 1/30) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : ‖u‖ < 1) :
    ‖T t y (1-(a:ℂ)*u)‖ ≤ 3 ∧ y ≤ 3*(1-‖A t y (1-(a:ℂ)*u)‖) := by
  obtain ⟨hx,hi⟩ := disk_geometry a u ha ha1 hu
  exact bounds ht hy hy1 hx hi

theorem normalize {t y : ℝ} {x d g : ℂ} (hx : x ≠ 0) (hd : den t y x ≠ 0)
    (hg : d*g=(y:ℂ)*(((1-t:ℝ):ℂ)-x)/x) :
    T t y x*(1+d*g)=1 := by
  rw [hg,T]
  have he : x*(1+(y:ℂ)*(((1-t:ℝ):ℂ)-x)/x)=den t y x := by
    unfold den
    push_cast
    field_simp [hx] <;> ring
  calc
    _ = (x*(1+(y:ℂ)*(((1-t:ℝ):ℂ)-x)/x))/den t y x := by ring
    _ = _ := by rw [he,div_self hd]

private theorem den_sq (t y : ℝ) (x : ℂ) :
    ‖den t y x‖^2 = (1-y)^2*‖x‖^2+2*(1-y)*y*(1-t)*x.re+(y*(1-t))^2 := by
  simp [den,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im] <;> ring

private theorem norms {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) :
    ‖1-A t y x‖ = y*(1-t)/‖den t y x‖ ∧
    ‖A t y x‖ = (1-y)*‖x‖/‖den t y x‖ := by
  have hd := den_ne ht hy hy1 hx
  have he : 1-A t y x = ((y*(1-t):ℝ):ℂ)/den t y x := by
    rw [A,T]
    field_simp [hd]
    unfold den
    ring
  constructor
  · rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hy (sub_nonneg.mpr ht.le))]
  · rw [A,T,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy1)]
    ring

/-- On the whole right half-plane the complement satisfies the semidisk estimate. -/
theorem complement_sq {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) : ‖1-A t y x‖^2 ≤ 2*(1-‖A t y x‖) := by
  have hd := norm_pos_iff.mpr (den_ne ht hy hy1 hx)
  obtain ⟨he,ha⟩ := norms ht hy hy1 hx
  have hsum : ‖1-A t y x‖^2+‖A t y x‖^2 ≤ 1 := by
    calc
      _ = ((y*(1-t))^2+((1-y)*‖x‖)^2)/‖den t y x‖^2 := by rw [he,ha]; ring
      _ ≤ 1 := by
        apply (div_le_one (sq_pos_of_pos hd)).mpr
        rw [den_sq]
        nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hy1) hy)
          (sub_nonneg.mpr ht.le)) hx.le]
  nlinarith only [hsum,sq_nonneg (1-‖A t y x‖)]

/-- The norm of the complementary coefficient is nondecreasing throughout a row,
including at y=0 and y=1. -/
theorem complement_mono {t y₁ y₂ : ℝ} {x : ℂ} (ht : t < 1) (h₁ : 0 ≤ y₁)
    (h12 : y₁ ≤ y₂) (h₂ : y₂ ≤ 1) (hx : 0 < x.re) :
    ‖1-A t y₁ x‖ ≤ ‖1-A t y₂ x‖ := by
  have h₁' := h12.trans h₂
  have h₂' := h₁.trans h12
  have hnorm : y₁*‖den t y₂ x‖ ≤ y₂*‖den t y₁ x‖ := by
    apply le_of_sq_le_sq _ (mul_nonneg h₂' (norm_nonneg _))
    rw [mul_pow,mul_pow,den_sq,den_sq]
    have hp := mul_nonneg (sub_nonneg.mpr h12)
      (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg h₁ (sub_nonneg.mpr h₂))
        (mul_nonneg h₂' (sub_nonneg.mpr h₁'))) (sq_nonneg ‖x‖))
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₁) h₂')
        (sub_nonneg.mpr ht.le)) hx.le))
    nlinarith only [hp]
  rw [(norms ht h₁ h₁' hx).1,(norms ht h₂' h₂ hx).1]
  apply (div_le_div_iff₀ (norm_pos_iff.mpr (den_ne ht h₁ h₁' hx))
    (norm_pos_iff.mpr (den_ne ht h₂' h₂ hx))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hnorm (sub_nonneg.mpr ht.le)]

theorem complement_sqrt {t y : ℝ} {x : ℂ} (ht : t < 1) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hx : 0 < x.re) : 2*‖1-A t y x‖ ≤ (17/6)*Real.sqrt (1-‖A t y x‖) := by
  have h := complement_sq ht hy hy1 hx
  have hg : 0 ≤ 1-‖A t y x‖ := by nlinarith only [h,sq_nonneg ‖1-A t y x‖]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt hg]
  nlinarith only [h,hg]

end WastlundQueueCenteredPivot
