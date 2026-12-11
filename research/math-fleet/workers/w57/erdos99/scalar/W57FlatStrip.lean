import Mathlib

namespace W57.FlatStrip

/-- Dimensionless version of the simultaneous parabolic bulge estimate. -/
theorem normalized_bulge_budget (x p I : ℝ)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (hp : 0 ≤ p) (hp2 : p^2 ≤ 12)
    (hI : p*x/12-p^3*x^2/144 ≤ I) :
    p*x ≤ 16*I := by
  have h1 := mul_le_mul_of_nonneg_right hp2 hx
  have h2 : p^2*x ≤ 3 := by linarith
  have h3 := mul_nonneg (show 0 ≤ p*x from mul_nonneg hp hx)
    (show 0 ≤ 3-p^2*x by linarith)
  nlinarith

theorem energy_cubic_budget (m R E D p : ℝ)
    (_hR : 0 ≤ R) (hRD : R ≤ D) (hE : 0 ≤ E)
    (hD : 0 ≤ D) (hp : p ≤ 6) (he : 3*E ≤ 4*p*D)
    (hm : m^3 ≤ 8*R*E) :
    m^3 ≤ 64*D^2 := by
  have h1 := mul_le_mul_of_nonneg_right hRD hE
  have h2 := mul_le_mul_of_nonneg_right hp hD
  have h3 : E ≤ 8*D := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 hD
  nlinarith

theorem cube_to_linear (m a D : ℝ)
    (hm : 0 ≤ m) (ha : 0 ≤ a)
    (ha3 : a^3 = D^2) (hc : m^3 ≤ 64*D^2) :
    m ≤ 4*a := by
  by_contra! h
  have hmpos : 0 < m := by linarith
  have hpos : 0 < m^2+4*a*m+16*a^2 := by
    have h1 := mul_nonneg ha hm
    nlinarith [sq_nonneg a, mul_pos hmpos hmpos]
  have hprod := mul_pos (sub_pos.mpr h) hpos
  nlinarith

theorem strip_chord_budget (L p I B h D pi : ℝ)
    (hp : 0 ≤ p) (hI : 0 ≤ I)
    (hD : 0 ≤ D) (hpi : 0 < pi)
    (hP : p ≤ pi*D) (hb : I ≤ B+h*D)
    (hl : pi*L^3 ≤ 16*p*I) :
    L^3 ≤ 16*D*(B+h*D) := by
  have h1 := mul_le_mul_of_nonneg_right hP hI
  have h2 := mul_le_mul_of_nonneg_left hb (mul_nonneg (le_of_lt hpi) hD)
  by_contra! hbad
  have hpos := mul_pos hpi (sub_pos.mpr hbad)
  nlinarith

theorem midpoint_budget (s r : ℝ)
    (hr : 1 ≤ r) (hs : s ≤ r) :
    2+12*s+8*r ≤ 22*r := by linarith

end W57.FlatStrip
