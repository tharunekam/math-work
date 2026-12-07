import QuadraticPaletteFrames
import PlanarGram

namespace Erdos132.QuadraticPalettePlane
open Erdos132.QuadraticPaletteAlgebra Erdos132.QuadraticPaletteField
open Erdos132.QuadraticPaletteFrames Erdos132.PlanarGram

def coords (a : Plane) : ℝ × ℝ := (a 0,a 1)

def Flat (a b c : Plane) : Prop := area (coords a) (coords b) (coords c)=0

noncomputable def lengthSq (k : ℝ) (a b : Plane) : ℝ := k*sqDist a b

private theorem as_distance (a b : Plane) : distanceSq (coords a) (coords b)=sqDist a b := by
  exact (sqDist_coords a b).symm

theorem gram (k : ℝ) (a b c y : Plane) :
    determinant (lengthSq k a b) (lengthSq k a c) (lengthSq k b c)
      (lengthSq k a y) (lengthSq k b y) (lengthSq k c y)=0 := by
  unfold lengthSq
  rw [determinant_scale]
  have zero := gram_eq_zero a b c y
  change determinant (sqDist a b) (sqDist a c) (sqDist b c)
    (sqDist a y) (sqDist b y) (sqDist c y)=0 at zero
  rw [zero,mul_zero]

theorem scaled_heron (k : ℝ) (a b c : Plane) :
    4*lengthSq k a b*lengthSq k a c-
      (lengthSq k a b+lengthSq k a c-lengthSq k b c)^2=
      4*(k*area (coords a) (coords b) (coords c))^2 := by
  have identity := heron_area (coords a) (coords b) (coords c)
  simp only [as_distance] at identity
  unfold lengthSq
  linear_combination k^2*identity

theorem flat_swap (a b c : Plane) : Flat a b c ↔ Flat b a c := by
  unfold Flat area
  constructor <;> intro h <;> linear_combination -h

theorem flat_cycle (a b c : Plane) : Flat a b c ↔ Flat b c a := by
  unfold Flat area
  constructor <;> intro h <;> linear_combination h

/-- If the edges from a common line pair determine two collinear triples,
all three new sites on that line form a collinear triple. -/
theorem line_closed {a b c y : Plane} (ab : a≠b) (c_on : Flat a b c) (y_on : Flat a b y) :
    Flat a c y := by
  have eq := common_line (coords a) (coords b) (coords c) (coords y)
  change area (coords a) (coords b) (coords y)=0 at y_on
  change area (coords a) (coords b) (coords c)=0 at c_on
  simp only [as_distance,c_on,y_on,mul_zero,sub_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (sqDist_pos ab).ne'

theorem line_triple {a b c d e : Plane} (ab : a≠b)
    (hc : Flat a b c) (hd : Flat a b d) (he : Flat a b e) : Flat c d e := by
  have cd := line_closed ab hc hd
  have ce := line_closed ab hc he
  have de := line_closed ab hd he
  have h := area_split (coords a) (coords c) (coords d) (coords e)
  unfold Flat at *
  linarith only [h,cd,ce,de]

theorem nonflat_spread {a b c : Plane} (nonflat : ¬Flat a b c) (y : Plane) :
    ¬Flat a b y ∨ ¬Flat a c y ∨ ¬Flat b c y := by
  by_contra! zero
  apply nonflat
  have h := area_split (coords a) (coords b) (coords c) (coords y)
  rcases zero with ⟨a₁,a₂,a₃⟩
  unfold Flat at *
  linarith only [h,a₁,a₂,a₃]

theorem nonflat_spokes {K : Subfield ℝ} {x k : ℝ} (free : Independent K x)
    (scale : 0<k) {a b c y : Plane} (ab : a≠b) (nonflat : ¬Flat a b c)
    (d e f : K) (s t u : K × K)
    (hd : lengthSq k a b=(d:ℝ)) (he : lengthSq k a c=(e:ℝ))
    (hf : lengthSq k b c=(f:ℝ))
    (hs : lengthSq k a y=value x s) (ht : lengthSq k b y=value x t)
    (hu : lengthSq k c y=value x u) :
    (s.2:ℝ)=0 ∧ (t.2:ℝ)=0 ∧ (u.2:ℝ)=0 := by
  have pos : 0<(d:ℝ) := by
    rw [← hd]
    exact mul_pos scale (sqDist_pos ab)
  have h := scaled_heron k a b c
  rw [hd,he,hf] at h
  have nonzero : area (coords a) (coords b) (coords c)≠0 := nonflat
  have sqpos := sq_pos_of_ne_zero (mul_ne_zero scale.ne' nonzero)
  have positive : 0<4*(d:ℝ)*(e:ℝ)-((d:ℝ)+(e:ℝ)-(f:ℝ))^2 := by linarith only [h,sqpos]
  have eq := gram k a b c y
  rw [hd,he,hf,hs,ht,hu] at eq
  exact fixed_anchor_spokes free d e f s t u pos positive eq

end Erdos132.QuadraticPalettePlane

#print axioms Erdos132.QuadraticPalettePlane.gram
#print axioms Erdos132.QuadraticPalettePlane.scaled_heron
#print axioms Erdos132.QuadraticPalettePlane.line_closed
#print axioms Erdos132.QuadraticPalettePlane.line_triple
#print axioms Erdos132.QuadraticPalettePlane.nonflat_spread
#print axioms Erdos132.QuadraticPalettePlane.nonflat_spokes
