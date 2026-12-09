import Mathlib

/-! A strict convex diameter-preserving enclosure of any planar point set. -/

open Set Metric

namespace W57.StrictBallHull

/-- Centers of all closed radius-D disks that contain A. -/
def centers (A : Set ℂ) (D : ℝ) : Set ℂ := {z | ∀ p ∈ A, dist z p ≤ D}

/-- Intersection of all closed radius-D disks containing A. -/
def ballHull (A : Set ℂ) (D : ℝ) : Set ℂ := centers (centers A D) D

theorem subset_hull (A : Set ℂ) (D : ℝ) : A ⊆ ballHull A D := by
  intro x hx p hp
  exact (dist_comm x p).le.trans (hp x hx)

theorem hull_subset_centers {A : Set ℂ} {D : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) : ballHull A D ⊆ centers A D := by
  intro x hx p hp
  exact hx p (hA p hp)

theorem dist_le_of_mem_hull {A : Set ℂ} {D : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) {x y : ℂ}
    (hx : x ∈ ballHull A D) (hy : y ∈ ballHull A D) : dist x y ≤ D :=
  hx y (hull_subset_centers hA hy)

theorem diam_hull_le {A : Set ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) : Metric.diam (ballHull A D) ≤ D :=
  Metric.diam_le_of_forall_dist_le hD (fun _ hx _ hy => dist_le_of_mem_hull hA hx hy)

theorem isClosed_centers (A : Set ℂ) (D : ℝ) : IsClosed (centers A D) := by
  have he : centers A D = ⋂ p : A, closedBall p.val D := by
    ext x
    simp [centers,Metric.mem_closedBall]
  rw [he]
  exact isClosed_iInter fun _ => Metric.isClosed_closedBall

theorem isCompact_hull {A : Set ℂ} {D : ℝ} (hne : A.Nonempty)
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) : IsCompact (ballHull A D) := by
  obtain ⟨a,ha⟩ := hne
  apply (isCompact_closedBall a D).of_isClosed_subset (isClosed_centers _ _)
  exact fun _ hx => Metric.mem_closedBall.mpr (hull_subset_centers hA hx a ha)

private theorem dist_sq (u v : ℂ) :
    dist u v ^ 2 = (u.re-v.re)^2+(u.im-v.im)^2 := by
  rw [Complex.dist_eq_re_im,Real.sq_sqrt (by positivity)]

/-- Squared distance from an affine combination to an arbitrary center. -/
theorem chord_sq (x y p : ℂ) {a b : ℝ} (hab : a+b=1) :
    dist (a • x+b • y) p^2 =
      a*dist x p^2 + b*dist y p^2-a*b*dist x y^2 := by
  rw [show a = 1-b by linarith]
  simp only [dist_sq,Complex.real_smul,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  ring

/-- The deficit from D² is independent of the disk center. -/
theorem uniform_chord_sq {A : Set ℂ} {D : ℝ} {x y : ℂ}
    (hx : x ∈ centers A D) (hy : y ∈ centers A D) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    ∀ p ∈ A, dist (a • x+b • y) p^2 ≤ D^2-a*b*dist x y^2 := by
  intro p hp
  rw [chord_sq x y p hab]
  have hu := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hx p hp) 2) ha
  have hv := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hy p hp) 2) hb
  have he : a*D^2+b*D^2=D^2 := by rw [← add_mul,hab,one_mul]
  linarith only [hu,hv,he]

/-- Every strict combination has an explicit neighborhood inside the intersection,
even when the family of radius-D disks is infinite. -/
theorem ball_subset_centers_of_chord {A : Set ℂ} {D : ℝ} (hD : 0 < D) {x y : ℂ}
    (hx : x ∈ centers A D) (hy : y ∈ centers A D) (hne : x ≠ y)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) :
    0 < D-Real.sqrt (D^2-a*b*dist x y^2) ∧
    ball (a • x+b • y) (D-Real.sqrt (D^2-a*b*dist x y^2)) ⊆ centers A D := by
  have hdxy : 0 < a*b*dist x y^2 := mul_pos (mul_pos ha hb) (pow_pos (dist_pos.mpr hne) 2)
  have hrad : Real.sqrt (D^2-a*b*dist x y^2) < D :=
    (Real.sqrt_lt' hD).mpr (by linarith only [hdxy])
  refine ⟨sub_pos.mpr hrad,?_⟩
  intro z hz p hp
  have hz' := Metric.mem_ball.mp hz
  have hs := Real.le_sqrt_of_sq_le (uniform_chord_sq hx hy ha.le hb.le hab p hp)
  have ht := dist_triangle z (a • x+b • y) p
  linarith only [hz',hs,ht]

theorem strictConvex_centers (A : Set ℂ) {D : ℝ} (hD : 0 < D) :
    StrictConvex ℝ (centers A D) := by
  intro x hx y hy hne a b ha hb hab
  obtain ⟨hr,hball⟩ := ball_subset_centers_of_chord hD hx hy hne ha hb hab
  apply mem_interior_iff_mem_nhds.mpr
  exact Metric.mem_nhds_iff.mpr ⟨_,hr,hball⟩

theorem strictConvex_hull (A : Set ℂ) {D : ℝ} (hD : 0 < D) :
    StrictConvex ℝ (ballHull A D) := strictConvex_centers _ hD

/-- The enclosure has nonempty planar interior when A contains two distinct points. -/
theorem interior_hull_nonempty {A : Set ℂ} {D : ℝ} (hD : 0 < D) {x y : ℂ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) : (interior (ballHull A D)).Nonempty := by
  refine ⟨(1/2:ℝ) • x+(1/2:ℝ) • y,?_⟩
  exact strictConvex_hull A hD (subset_hull A D hx) (subset_hull A D hy) hne
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)

/-- A single enclosure for the planar crossing argument, with exact diameter D
when A contains a pair at distance D. -/
theorem exists_strict_container {A : Set ℂ} {D : ℝ}
    (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D) {x y : ℂ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hdiam : dist x y = D) :
    ∃ K : Set ℂ, A ⊆ K ∧ IsCompact K ∧ StrictConvex ℝ K ∧
      (interior K).Nonempty ∧ Metric.diam K = D ∧ ∀ u ∈ K, ∀ v ∈ K, dist u v ≤ D := by
  have hD : 0 < D := hdiam ▸ dist_pos.mpr hne
  have hK := isCompact_hull ⟨x,hx⟩ hA
  have hsub := subset_hull A D
  have hle := Metric.dist_le_diam_of_mem hK.isBounded (hsub hx) (hsub hy)
  exact ⟨ballHull A D,hsub,hK,strictConvex_hull A hD,interior_hull_nonempty hD hx hy hne,
    le_antisymm (diam_hull_le hD.le hA) (hdiam ▸ hle),fun _ hu _ hv => dist_le_of_mem_hull hA hu hv⟩

#print axioms uniform_chord_sq
#print axioms strictConvex_hull
#print axioms exists_strict_container

end W57.StrictBallHull
