import Mathlib.Tactic

namespace Erdos132.BoundaryPins

/-- Numerator of the excess over the unit disk for a radius-r direction of
signed half-angle tangent t, when p−q=(x,y) in the frame at the middle pin.
The positive denominator is 1+t². -/
def circleExcess (r x y t : ℝ) : ℝ :=
  (1+t^2)*(r^2+x^2+y^2-1)+2*r*((1-t^2)*x+2*t*y)

theorem middle_constraints {r x y u v : ℝ} (hr : 0<r) (hu : 0<u) (hv : 0<v)
    (touch : r^2+x^2+y^2+2*r*x=1)
    (left : circleExcess r x y u≤0) (right : circleExcess r x y (-v)≤0) :
    -x*v≤y ∧ y≤x*u := by
  have base : r^2+x^2+y^2-1= -(2*r*x) := by linarith only [touch]
  unfold circleExcess at left right
  rw [base] at left right
  have l : (4*r*u)*(y-x*u)≤0 := by
    calc
      (4*r*u)*(y-x*u) = (1+u^2)*(-(2*r*x))+2*r*((1-u^2)*x+2*u*y) := by ring
      _ ≤ 0 := left
  have h : (4*r*v)*(-y-x*v)≤0 := by
    calc
      (4*r*v)*(-y-x*v) = (1+(-v)^2)*(-(2*r*x))+2*r*((1-(-v)^2)*x+2*(-v)*y) := by ring
      _ ≤ 0 := right
  constructor
  · by_contra! hn
    have hy : 0 < -y-x*v := by linarith only [hn]
    exact (not_lt_of_ge h) (mul_pos (by positivity) hy)
  · by_contra! hn
    exact (not_lt_of_ge l) (mul_pos (by positivity) (sub_pos.mpr hn))

theorem middle_direction_positive {x y u v : ℝ} (hu : 0<u) (hv : 0<v)
    (hn : 0<x^2+y^2) (lo : -x*v≤y) (hi : y≤x*u) : 0<x := by
  have nx : 0≤x := by
    by_contra! h
    nlinarith only [mul_neg_of_neg_of_pos h (add_pos hu hv),lo,hi]
  by_contra! h
  have hx : x=0 := le_antisymm h nx
  rw [hx] at lo hi hn
  have hy : y=0 := le_antisymm (by simpa using hi) (by simpa using lo)
  rw [hy] at hn
  norm_num at hn

private theorem square_from_strip {x z t : ℝ} (nx : 0≤x) (nz : 0≤z) (nt : 0≤t)
    (hi : z≤x*t) (short : 3*t^2≤1) : 3*z^2≤x^2 := by
  have prod := mul_nonneg (sub_nonneg.mpr hi) (add_nonneg (mul_nonneg nx nt) nz)
  have cap := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr short)
  nlinarith only [prod,cap]

/-- The sum of the squared coordinates is the physical squared center separation.
A feasible middle contact forces a short complementary arc in the defining disk. -/
theorem far_center_impossible {r x y u v : ℝ} (hr : 0<r) (hu : 0<u) (hv : 0<v)
    (hn : 0<x^2+y^2) (su : 3*u^2≤1) (sv : 3*v^2≤1)
    (touch : r^2+x^2+y^2+2*r*x=1)
    (left : circleExcess r x y u≤0) (right : circleExcess r x y (-v)≤0) :
    r^2+x^2+y^2+r*Real.sqrt (3*(x^2+y^2))≤1 := by
  obtain ⟨lo,hi⟩ := middle_constraints hr hu hv touch left right
  have nx := middle_direction_positive hu hv hn lo hi
  have bound : 3*y^2≤x^2 := by
    by_cases hy : 0≤y
    · exact square_from_strip nx.le hy hu.le hi su
    · have nz : 0≤ -y := by linarith only [hy]
      have lim : -y≤x*v := by linarith only [lo]
      simpa using square_from_strip nx.le nz hv.le lim sv
  have rad := Real.sq_sqrt (show 0≤3*(x^2+y^2) by positivity)
  have cmp : Real.sqrt (3*(x^2+y^2))≤2*x := by
    by_contra! h
    have pos := mul_pos (sub_pos.mpr h)
      (show 0<Real.sqrt (3*(x^2+y^2))+2*x by positivity)
    nlinarith only [pos,rad,bound]
  nlinarith only [mul_nonneg hr.le (sub_nonneg.mpr cmp),touch]

/-- If the mate disk lies on the inward side at both extremes and the middle ray,
a defining center on the same diameter circle cannot create this middle contact:
the direction p−q would point strictly into the mate hemisphere. -/
theorem same_ring_impossible {r x y u v A B : ℝ} (hr : 0<r) (hu : 0<u) (hv : 0<v)
    (hn : 0<x^2+y^2) (touch : r^2+x^2+y^2+2*r*x=1)
    (left : circleExcess r x y u≤0) (right : circleExcess r x y (-v)≤0)
    (inward : 0<A) (inLeft : 0<(1-u^2)*A+2*u*B)
    (inRight : 0<(1-v^2)*A-2*v*B) : 0<x*A+y*B := by
  obtain ⟨lo,hi⟩ := middle_constraints hr hu hv touch left right
  have nx := middle_direction_positive hu hv hn lo hi
  have ap : 0<A+u*B := by
    nlinarith only [mul_pos inward (show 0<1+u^2 by positivity),inLeft]
  have am : 0<A-v*B := by
    nlinarith only [mul_pos inward (show 0<1+v^2 by positivity),inRight]
  by_cases hb : 0≤B
  · nlinarith only [mul_pos nx am,mul_nonneg (sub_nonneg.mpr lo) hb]
  · have nb : 0≤ -B := by linarith only [hb]
    nlinarith only [mul_pos nx ap,mul_nonneg (sub_nonneg.mpr hi) nb]

end Erdos132.BoundaryPins

#print axioms Erdos132.BoundaryPins.middle_constraints
#print axioms Erdos132.BoundaryPins.middle_direction_positive
#print axioms Erdos132.BoundaryPins.far_center_impossible
#print axioms Erdos132.BoundaryPins.same_ring_impossible
