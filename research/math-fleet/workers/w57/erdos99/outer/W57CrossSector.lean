import Mathlib

/-! Sector obstructions for a set of cross displacements in the real plane. -/

open scoped Classical

namespace W57.CrossSector

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private noncomputable def ux (z : ℂ) : ℝ := z.re / ‖z‖
private noncomputable def uy (z : ℂ) : ℝ := z.im / ‖z‖

private theorem direction_sq {z : ℂ} (hz : 0 < ‖z‖) : (ux z)^2+(uy z)^2=1 := by
  dsimp [ux,uy]
  field_simp [hz.ne']
  nlinarith only [norm_sq z]

private noncomputable def proj (c d : ℂ) : ℝ := c.re*(ux d)+c.im*(uy d)

private theorem proj_mul {c d : ℂ} (hd : 0 < ‖d‖) :
    proj c d * ‖d‖ = c.re*d.re+c.im*d.im := by
  dsimp [proj,ux,uy]
  field_simp [hd.ne'] <;> ring

/-- The angle of a blocking witness has cosine at most (r−1)/(2D).
The homogeneous version avoids special cases involving inverse cosines. -/
theorem blocker_dot_bound {c d : ℂ} {D : ℝ}
    (hc : 1 < ‖c‖) (hcD : ‖c‖ ≤ D) (hd : 0 < ‖d‖) (hdD : ‖d‖ ≤ D)
    (hgap : D^2+‖c‖ ≤ dist c d ^ 2) :
    2*D*(c.re*d.re+c.im*d.im) ≤ ‖c‖*(‖c‖-1)*‖d‖ := by
  have hD : 0 ≤ D := (norm_nonneg c).trans hcD
  have hcSq : ‖c‖^2 ≤ D^2 := by exact pow_le_pow_left₀ (norm_nonneg c) hcD _
  have hp : 0 ≤ D*(D+‖d‖)-‖c‖*(‖c‖-1) := by
    nlinarith only [hcSq,mul_nonneg hD hd.le,norm_nonneg c]
  have hg : 2*(c.re*d.re+c.im*d.im) ≤ ‖c‖^2+‖d‖^2-D^2-‖c‖ := by
    rw [Complex.dist_eq_re_im,Real.sq_sqrt (by positivity)] at hgap
    nlinarith only [norm_sq c,norm_sq d,hgap]
  nlinarith only [mul_le_mul_of_nonneg_left hg hD,mul_nonneg (sub_nonneg.mpr hdD) hp]

private theorem projection_le {c d : ℂ} {D : ℝ}
    (hc : 1 < ‖c‖) (hcD : ‖c‖ ≤ D) (hd : 0 < ‖d‖) (hdD : ‖d‖ ≤ D)
    (hgap : D^2+‖c‖ ≤ dist c d ^ 2) : 2*proj c d ≤ ‖c‖-1 := by
  have hD : 0 < D := (zero_lt_one.trans hc).trans_le hcD
  have hb := blocker_dot_bound hc hcD hd hdD hgap
  have hp : 2*D*proj c d ≤ ‖c‖*(‖c‖-1) := by
    refine le_of_mul_le_mul_right ?_ hd
    calc
      (2*D*proj c d)*‖d‖ = 2*D*(c.re*d.re+c.im*d.im) := by rw [mul_assoc,proj_mul hd]
      _ ≤ _ := hb
  by_contra! h
  nlinarith only [hp,mul_lt_mul_of_pos_left h hD,
    mul_le_mul_of_nonneg_right hcD (sub_nonneg.mpr hc.le)]

/-- Even without connectivity, some two directions make an angle greater than 60 degrees. -/
theorem exists_angle_gt_sixty {Z : Finset ℂ} {D : ℝ} (hne : Z.Nonempty)
    (hsize : ∀ c ∈ Z, 1 < ‖c‖ ∧ ‖c‖ ≤ D)
    (hgap : ∀ c ∈ Z, ∃ d ∈ Z, D^2+‖c‖ ≤ dist c d ^ 2) :
    ∃ c ∈ Z, ∃ d ∈ Z, 2*(c.re*d.re+c.im*d.im) < ‖c‖*‖d‖ := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨d,hd,h⟩ := hgap c hc
  have hd0 := zero_lt_one.trans (hsize d hd).1
  have hp := projection_le (hsize c hc).1 (hsize c hc).2 hd0 (hsize d hd).2 h
  refine ⟨c,hc,d,hd,?_⟩
  nlinarith only [mul_lt_mul_of_pos_right (show 2*proj c d < ‖c‖ by linarith) hd0,
    proj_mul (c := c) hd0]

private theorem same_half_unit {x y a b : ℝ}
    (hxy : x^2+y^2=1) (hab : a^2+b^2=1) (hx : 1/2 ≤ x) (ha : 1/2 ≤ a)
    (hsign : 0 ≤ y*b) : 1/2 ≤ x*a+y*b := by
  have ordered (x y a b : ℝ) (hxy : x^2+y^2=1) (hab : a^2+b^2=1)
      (hx : 1/2 ≤ x) (ha : 1/2 ≤ a) (h : x ≤ a) (hs : 0 ≤ y*b) : 1/2 ≤ x*a+y*b := by
    have hx0 : 0 ≤ x := by linarith
    have ha1 : a ≤ 1 := by nlinarith only [hab,sq_nonneg b,ha]
    have hbY : |b| ≤ |y| := by
      have hbc : |b|^2 ≤ |y|^2 := by
        rw [sq_abs,sq_abs]
        nlinarith only [hxy,hab,pow_le_pow_left₀ hx0 h 2]
      exact (sq_le_sq₀ (abs_nonneg b) (abs_nonneg y)).mp hbc
    have hp := mul_le_mul_of_nonneg_right hbY (abs_nonneg b)
    have hp' : b^2 ≤ y*b := by
      calc
        b^2 = |b| * |b| := by rw [← pow_two, sq_abs]
        _ ≤ |y| * |b| := hp
        _ = y*b := by rw [← abs_mul,abs_of_nonneg hs]
    nlinarith only [hp',hab,hx,
      mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1+a-x by linarith)]
  by_cases hxA : x ≤ a
  · exact ordered x y a b hxy hab hx ha hxA hsign
  · simpa only [mul_comm a x,mul_comm b y] using
      ordered a b x y hab hxy ha hx (le_of_not_ge hxA) (by simpa only [mul_comm b y] using hsign)

private theorem same_half {c d : ℂ} (hc : 0 < ‖c‖) (hd : 0 < ‖d‖)
    (hx : ‖c‖ ≤ 2*c.re) (ha : ‖d‖ ≤ 2*d.re) (hs : 0 ≤ c.im*d.im) :
    ‖c‖ ≤ 2*proj c d := by
  have hr (z : ℂ) (hz : 0 < ‖z‖) (hb : ‖z‖ ≤ 2*z.re) : 1/2 ≤ ux z := by
    apply (le_div_iff₀ hz).mpr
    linarith
  have hsign : 0 ≤ uy c * uy d := by
    dsimp [uy]; rw [div_mul_div_comm]
    exact div_nonneg hs (mul_pos hc hd).le
  have h := same_half_unit (direction_sq hc) (direction_sq hd) (hr c hc hx) (hr d hd ha) hsign
  have heq : (ux c*ux d+uy c*uy d)*‖c‖=proj c d := by
    dsimp [ux,uy,proj]
    field_simp [hc.ne',hd.ne'] <;> ring
  nlinarith only [mul_le_mul_of_nonneg_right h hc.le,heq]

/-- Unit-step connectivity of the actual finite set of displacements. -/
def StepConnected (Z : Finset ℂ) : Prop :=
  ∀ c d : ↥Z, Relation.ReflTransGen (fun x y : ↥Z => dist (x:ℂ) (y:ℂ) ≤ 1) c d

private theorem reaches_strip {Z : Finset ℂ} (hcon : StepConnected Z)
    (c d : ↥Z) (hop : (c:ℂ).im*(d:ℂ).im < 0) :
    ∃ z : ↥Z, |(z:ℂ).im| ≤ 1/2 := by
  by_contra! hn
  have no_flip (x y : ↥Z) (hx : (x:ℂ).im < 0) (hy : 0 ≤ (y:ℂ).im)
      (hxy : dist (x:ℂ) (y:ℂ) ≤ 1) : False := by
    have hh := Complex.abs_im_le_norm ((x:ℂ)-(y:ℂ))
    rw [Complex.sub_im,← dist_eq_norm] at hh
    have hv := (abs_le.mp (hh.trans hxy)).1
    have h₁ := hn x
    have h₂ := hn y
    rw [abs_of_neg hx] at h₁
    rw [abs_of_nonneg hy] at h₂
    linarith
  have step (x y : ↥Z) (hxy : dist (x:ℂ) (y:ℂ) ≤ 1) :
      ((x:ℂ).im < 0 ↔ (y:ℂ).im < 0) := by
    constructor
    · intro hx; by_contra! hy
      exact no_flip x y hx hy hxy
    · intro hy; by_contra! hx
      exact no_flip y x hy hx (by simpa only [dist_comm (y:ℂ) (x:ℂ)] using hxy)
  have hp (x y : ↥Z) (h : Relation.ReflTransGen (fun x y : ↥Z => dist (x:ℂ) (y:ℂ) ≤ 1) x y) :
      (x:ℂ).im < 0 ↔ (y:ℂ).im < 0 := by
    induction h with
    | refl => rfl
    | tail _ ht ih => exact ih.trans (step _ _ ht)
  have he := hp _ _ (hcon c d)
  by_cases hc0 : (c:ℂ).im < 0
  · exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hc0.le (he.mp hc0).le)) hop
  · exact (not_lt_of_ge (mul_nonneg (le_of_not_gt hc0) (le_of_not_gt (fun h => hc0 (he.mpr h))))) hop

private theorem strip_projection {c d : ℂ} (hc : 1 < ‖c‖) (hd : 0 < ‖d‖)
    (hx : ‖c‖ ≤ 2*c.re) (ha : ‖d‖ ≤ 2*d.re) (hy : |c.im| ≤ 1/2) :
    ‖c‖-1 < 2*proj c d := by
  let k := Real.sqrt 3
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hkSq : k^2=3 := Real.sq_sqrt (by norm_num)
  have hkl : k < 2 := by nlinarith only [hkSq,hk]
  have x0 : 0 ≤ c.re := by linarith
  have hySq : c.im^2 ≤ (1/2:ℝ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have bound : ‖c‖-1+k/2 < c.re := by
    by_contra! hn
    have hs := pow_le_pow_left₀ x0 hn 2
    nlinarith only [hs,hySq,norm_sq c,hkSq,mul_pos (sub_pos.mpr hc) (sub_pos.mpr hkl)]
  have hua : 1/2 ≤ ux d := by apply (le_div_iff₀ hd).mpr; linarith
  have hub : |uy d| ≤ k/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ k/2)).mp
    rw [sq_abs]
    nlinarith only [direction_sq hd,hkSq,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hua 2]
  have hprod : -(k/4) ≤ c.im*uy d := by
    have h := mul_le_mul hy hub (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2)
    rw [← abs_mul] at h
    linarith only [(abs_le.mp h).1]
  dsimp only [proj]
  nlinarith only [bound,mul_le_mul_of_nonneg_left hua x0,hprod]

/-- In coordinates with the proposed sector bisector as the positive real axis,
the inequalities norm(z) ≤ 2 re(z) describe the closed sector of opening 120°. -/
theorem not_in_sector_one_twenty {Z : Finset ℂ} {D : ℝ} (hne : Z.Nonempty)
    (hcon : StepConnected Z) (hsize : ∀ c ∈ Z, 1 < ‖c‖ ∧ ‖c‖ ≤ D)
    (hgap : ∀ c ∈ Z, ∃ d ∈ Z, D^2+‖c‖ ≤ dist c d ^ 2) :
    ¬ ∀ c ∈ Z, ‖c‖ ≤ 2*c.re := by
  intro hsector
  obtain ⟨c,hc⟩ := hne
  obtain ⟨d,hd,hblock⟩ := hgap c hc
  have d0 := zero_lt_one.trans (hsize d hd).1
  have bound := projection_le (hsize c hc).1 (hsize c hc).2 d0 (hsize d hd).2 hblock
  have hsign : c.im*d.im < 0 := by
    by_contra! hs
    have hh := same_half (zero_lt_one.trans (hsize c hc).1) d0 (hsector _ hc) (hsector _ hd) hs
    linarith
  obtain ⟨⟨z,hz⟩,hstrip⟩ := reaches_strip hcon ⟨c,hc⟩ ⟨d,hd⟩ hsign
  obtain ⟨w,hw,hb⟩ := hgap z hz
  have w0 := zero_lt_one.trans (hsize w hw).1
  exact (not_lt_of_ge (projection_le (hsize z hz).1 (hsize z hz).2 w0 (hsize w hw).2 hb))
    (strip_projection (hsize z hz).1 w0 (hsector _ hz) (hsector _ hw) hstrip)

#print axioms blocker_dot_bound
#print axioms exists_angle_gt_sixty
#print axioms not_in_sector_one_twenty

end W57.CrossSector
