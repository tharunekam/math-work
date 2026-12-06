import Mathlib

namespace W57.Circumcircle

/-- The signed determinant of two planar vectors in complex coordinates. -/
noncomputable def det (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re

private theorem coordinate_identity (a b x y s t : ℝ)
    (hw : (a + x) ^ 2 + (b + y) ^ 2 = a ^ 2 + b ^ 2)
    (hv : (a + s) ^ 2 + (b + t) ^ 2 = a ^ 2 + b ^ 2) :
    4 * (a ^ 2 + b ^ 2) * (x * t - y * s) ^ 2 =
      (x ^ 2 + y ^ 2) * ((x - s) ^ 2 + (y - t) ^ 2) * (s ^ 2 + t ^ 2) := by
  have hx : (x ^ 2 + y ^ 2) * t - (s ^ 2 + t ^ 2) * y =
      -2 * a * (x * t - y * s) := by
    linear_combination t * hw - y * hv
  have hy : x * (s ^ 2 + t ^ 2) - s * (x ^ 2 + y ^ 2) =
      -2 * b * (x * t - y * s) := by
    linear_combination x * hv - s * hw
  calc
    _ = (-2 * a * (x * t - y * s)) ^ 2 + (-2 * b * (x * t - y * s)) ^ 2 := by ring
    _ = ((x ^ 2 + y ^ 2) * t - (s ^ 2 + t ^ 2) * y) ^ 2 +
        (x * (s ^ 2 + t ^ 2) - s * (x ^ 2 + y ^ 2)) ^ 2 := by rw [hx, hy]
    _ = _ := by ring

private theorem norm_sq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem dist_sq_coords (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- The product of the three chord lengths equals twice the radius times the
absolute determinant. The identity also allows coincident points. -/
theorem chord_product {z w v : ℂ} (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖) :
    2 * ‖z‖ * |det (w - z) (v - z)| = dist z w * dist w v * dist v z := by
  have hw' : w.re ^ 2 + w.im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← norm_sq_coords w, ← norm_sq_coords z, hw]
  have hv' : v.re ^ 2 + v.im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← norm_sq_coords v, ← norm_sq_coords z, hv]
  have hcoords := coordinate_identity z.re z.im (w.re - z.re) (w.im - z.im)
    (v.re - z.re) (v.im - z.im)
    (by convert hw' using 1 <;> ring) (by convert hv' using 1 <;> ring)
  have hsquare : (2 * ‖z‖ * |det (w - z) (v - z)|) ^ 2 =
      (dist z w * dist w v * dist v z) ^ 2 := by
    simp only [mul_pow, sq_abs, norm_sq_coords, dist_sq_coords, det, Complex.sub_re,
      Complex.sub_im]
    linear_combination hcoords
  calc
    _ = Real.sqrt ((2 * ‖z‖ * |det (w - z) (v - z)|) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt ((dist z w * dist w v * dist v z) ^ 2) := congrArg Real.sqrt hsquare
    _ = _ := Real.sqrt_sq (by positivity)

/-- Three distinct points of one circle have a nonzero planar determinant. -/
theorem abs_det_pos {z w v : ℂ} (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
    (hzw : z ≠ w) (hwv : w ≠ v) (hvz : v ≠ z) : 0 < |det (w - z) (v - z)| := by
  by_contra! h
  have hzero := le_antisymm h (abs_nonneg (det (w - z) (v - z)))
  have hprod := chord_product hw hv
  rw [hzero, mul_zero] at hprod
  exact (ne_of_gt (mul_pos (mul_pos (dist_pos.mpr hzw) (dist_pos.mpr hwv))
    (dist_pos.mpr hvz))) hprod.symm

/-- Bounds on the three chord lengths and a determinant gap give a radius bound. -/
theorem radius_le_of_chord_bounds {z w v : ℂ} {A B C δ : ℝ}
    (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
    (hzw : dist z w ≤ A) (hwv : dist w v ≤ B) (hvz : dist v z ≤ C)
    (hδ : 0 < δ) (hgap : δ ≤ |det (w - z) (v - z)|) :
    ‖z‖ ≤ A * B * C / (2 * δ) := by
  have hA : 0 ≤ A := dist_nonneg.trans hzw
  have hB : 0 ≤ B := dist_nonneg.trans hwv
  have htwo : dist z w * dist w v ≤ A * B :=
    mul_le_mul hzw hwv dist_nonneg hA
  have hprod : dist z w * dist w v * dist v z ≤ A * B * C :=
    mul_le_mul htwo hvz dist_nonneg (mul_nonneg hA hB)
  have harea : 2 * ‖z‖ * δ ≤ 2 * ‖z‖ * |det (w - z) (v - z)| :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  rw [chord_product hw hv] at harea
  apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).2
  nlinarith only [harea.trans hprod]

/-- Two consecutive chords of length at most L suffice to bound the radius by L³/δ. -/
theorem radius_le_of_short_chords {z w v : ℂ} {L δ : ℝ}
    (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
    (hzw : dist z w ≤ L) (hwv : dist w v ≤ L)
    (hδ : 0 < δ) (hgap : δ ≤ |det (w - z) (v - z)|) :
    ‖z‖ ≤ L ^ 3 / δ := by
  have hvz : dist v z ≤ 2 * L := by
    rw [dist_comm v z]
    linarith only [dist_triangle z w v, hzw, hwv]
  have hr := radius_le_of_chord_bounds hw hv hzw hwv hvz hδ hgap
  have hpos : 0 < 2 * δ := by positivity
  have hmul := (le_div_iff₀ hpos).1 hr
  apply (le_div_iff₀ hδ).2
  nlinarith only [hmul]

end W57.Circumcircle

#print axioms W57.Circumcircle.chord_product
#print axioms W57.Circumcircle.radius_le_of_chord_bounds
