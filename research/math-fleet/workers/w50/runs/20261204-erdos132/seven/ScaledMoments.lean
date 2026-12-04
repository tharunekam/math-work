module
public import CenteredMoments

public section
namespace Erdos132.Seven

open Erdos132.PlanarGram

/-- Isotropic rescaling by the inverse square root of a squared radius. -/
@[expose] noncomputable def normalizePlane (a : ℝ) (p : Plane) : Plane :=
  WithLp.toLp 2 (fun i => p i / Real.sqrt a)

theorem sqDist_normalize (a : ℝ) (ha : 0 ≤ a) (p q : Plane) :
    sqDist (normalizePlane a p) (normalizePlane a q) = sqDist p q / a := by
  rw [sqDist_coords,sqDist_coords]
  change (p 0 / Real.sqrt a - q 0 / Real.sqrt a)^2 +
    (p 1 / Real.sqrt a - q 1 / Real.sqrt a)^2 = _
  rw [← sub_div, ← sub_div, div_pow, div_pow, Real.sq_sqrt ha, add_div]

/-- Moments for any centered equilateral triangle of positive squared
radius a. The normalized output uses the original, unscaled points. -/
theorem scaled_centered_triangle_moments (o u v w z : Plane) {a : ℝ} (ha : 0 < a)
    (hou : sqDist o u = a) (hov : sqDist o v = a) (how : sqDist o w = a)
    (huv : sqDist u v = 3*a) (huw : sqDist u w = 3*a) (hvw : sqDist v w = 3*a) :
    let t := sqDist o z/a
    let d₁ := sqDist u z/a
    let d₂ := sqDist v z/a
    let d₃ := sqDist w z/a
    d₁+d₂+d₃ = 3*(t+1) ∧
      (d₁-t-1)^2 + (d₂-t-1)^2 + (d₃-t-1)^2 = 6*t := by
  have unit {p q : Plane} (h : sqDist p q = a) :
      sqDist (normalizePlane a p) (normalizePlane a q) = 1 := by
    rw [sqDist_normalize a ha.le,h,div_self ha.ne']
  have triple {p q : Plane} (h : sqDist p q = 3*a) :
      sqDist (normalizePlane a p) (normalizePlane a q) = 3 := by
    rw [sqDist_normalize a ha.le,h,mul_div_cancel_right₀ _ ha.ne']
  have moments := centered_triangle_moments _ _ _ _ (normalizePlane a z)
    (unit hou) (unit hov) (unit how) (triple huv) (triple huw) (triple hvw)
  simpa only [sqDist_normalize a ha.le] using moments

end Erdos132.Seven
#print axioms Erdos132.Seven.sqDist_normalize
#print axioms Erdos132.Seven.scaled_centered_triangle_moments
