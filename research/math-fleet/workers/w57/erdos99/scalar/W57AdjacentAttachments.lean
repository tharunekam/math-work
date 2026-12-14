import Mathlib

/-! Coordinate-strip exclusion and component-count interfaces for
ADJACENT-BOUNDARY-ATTACHMENTS.md. Convex-envelope construction and the
global optimizer shape theorem are not asserted here. -/

namespace W57.AdjacentAttachments

private theorem square_bound {z c : ℝ} (hl : -c ≤ z) (hu : z ≤ c) :
    z^2 ≤ c^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hl] : 0 ≤ c+z)
  nlinarith only [hp]

/-- No one-separated intermediate site in a narrow boundary strip between
two unit neighbors of a common center. Coordinates: endpoints (0,0),(a,-b),
intermediate site (x,y), unit center (u,v). -/
theorem strip_exclusion {a b x y u v : ℝ}
    (ha : a ≤ 2) (hb : 0 ≤ b) (hb' : b ≤ 1/25)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hy : -b ≤ y) (hy' : y ≤ 0)
    (hs₀ : 1 ≤ x^2+y^2) (hs₁ : 1 ≤ (a-x)^2+(y+b)^2)
    (hq₀ : u^2+v^2 = 1) (hq₁ : (a-u)^2+(v+b)^2 = 1) :
    (x-u)^2+(y-v)^2 < 1 := by
  have hy2 : y^2 ≤ ((1:ℝ)/25)^2 :=
    square_bound (by linarith only [hy,hb']) (by linarith only [hy'])
  have hyb2 : (y+b)^2 ≤ ((1:ℝ)/25)^2 :=
    square_bound (by linarith only [hy]) (by linarith only [hy',hb'])
  have hxlo : (99:ℝ)/100 < x := by
    by_contra! hn
    have hs := square_bound (c := (99:ℝ)/100) (by linarith only [hx]) hn
    nlinarith only [hs,hy2,hs₀]
  have hxhi : (99:ℝ)/100 < a-x := by
    by_contra! hn
    have hs := square_bound (c := (99:ℝ)/100) (by linarith only [hxa]) hn
    nlinarith only [hs,hyb2,hs₁]
  have halo : (198:ℝ)/100 < a := by linarith only [hxlo,hxhi]
  have ha2 : ((198:ℝ)/100)^2 ≤ a^2 := by
    have hp := mul_nonneg (by linarith only [halo] : 0 ≤ a-198/100)
                         (by linarith only [halo] : 0 ≤ a+198/100)
    nlinarith only [hp]
  have hzm₁ : (x-a/2)^2 ≤ ((1:ℝ)/100)^2 :=
    square_bound (by linarith only [hxlo,ha]) (by linarith only [hxhi,ha])
  have hzm₂ : (y+b/2)^2 ≤ ((1:ℝ)/25)^2 :=
    square_bound (by linarith only [hy,hb']) (by linarith only [hy',hb'])
  have hqm : (u-a/2)^2+(v+b/2)^2 ≤ (1:ℝ)-((99:ℝ)/100)^2 := by
    nlinarith only [hq₀,hq₁,ha2,sq_nonneg b]
  nlinarith only [hzm₁,hzm₂,hqm,
    sq_nonneg ((x-a/2)+(u-a/2)),sq_nonneg ((y+b/2)+(v+b/2))]

/-- Every nontrivial path or cycle yields enough disjoint triple blocks. -/
theorem triple_blocks (v : ℕ) (hv : 3 ≤ v) : v ≤ 5 * (v / 3) := by
  omega

/-- The internal-vertex turning budget for two near-unit boundary edges. -/
theorem turn_cap {D e f θ : ℝ} (hD : 0 < D)
    (he : e ≤ 8/D) (hf : f ≤ 8/D) (hθ : θ < (3/5)*(e+f)) :
    θ < (48/5)/D := by
  calc
    θ < (3/5)*(e+f) := hθ
    _ ≤ (3/5)*(8/D+8/D) := mul_le_mul_of_nonneg_left (add_le_add he hf) (by norm_num)
    _ = (48/5)/D := by ring

end W57.AdjacentAttachments
