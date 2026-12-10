import Mathlib

namespace Erdos552

/-- A second gap-two family, with two adjacent optimizing integers. -/
theorem double_gap_two_factor (u w : ℤ) :
    let t := 2*u*(u-1)-2
    let s := 1+t+t*(t-u)+2*(u-1)
    let Q := t*(t+1)+t*w^2+(2*(s-1)-2*t^2-3*t)*w
    2*Q-(t-2*w)*(t-2*w+2) =
      4+2*(t-2)*(w-u)*(w-u+1) := by
  dsimp
  ring

theorem double_gap_two_nonneg (t j : ℤ) (ht : 2 ≤ t) :
    0 ≤ (t-2)*j*(j+1) := by
  have h : 0 ≤ j*(j+1) := by
    by_cases hj : 0 ≤ j
    · exact mul_nonneg hj (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  simpa [mul_assoc] using mul_nonneg (show 0 ≤ t-2 by omega) h

/-- Parameter bounds needed by the two quotient contradictions. -/
theorem double_gap_two_parameter_bounds (u r : ℤ) (hu : 8 ≤ u)
    (hr : r = u^2-2*u-1) : 4*u-6 < r ∧ 3 < r-2*u+4 := by
  have h := mul_nonneg (show 0 ≤ u-8 by omega) (show 0 ≤ u by omega)
  constructor <;> nlinarith only [h, hu, hr]

/-- The zero vacancy not meeting the positive anomaly demands many zero entries. -/
theorem double_gap_two_zero_row (u r n l0 l1 : ℤ)
    (hu : 8 ≤ u) (hr : 4*u-6 < r)
    (h0 : 0 ≤ l0) (h1 : 0 ≤ l1)
    (hdeg : n+l0+l1 = r+u)
    (hweight : l1 = r*(n-u+1)+2*u-3) :
    n = u-1 ∧ l0 = r-2*u+4 ∧ l1 = 2*u-3 := by
  have hupper : n ≤ u-1 := by
    by_contra h
    have h' : u ≤ n := by omega
    have hm := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ n-u by omega)
    nlinarith only [hm, hdeg, hweight, h0, h', hu]
  have hlower : u-1 ≤ n := by
    by_contra h
    have h' : n ≤ u-2 := by omega
    have hm := mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ u-2-n by omega)
    nlinarith only [hm, hweight, h1, hr, hu]
  have hn : n = u-1 := by omega
  have hl : l1 = 2*u-3 := by rw [hn] at hweight; nlinarith only [hweight]
  exact ⟨hn, by omega, hl⟩

/-- The unique zero class cannot supply the required number of vacancy neighbors. -/
theorem double_gap_two_zero_cap (u r n : ℤ) (hu : 8 ≤ u)
    (hr : 4*u-6 < r) (h : (r+2)*n ≤ 3*r+u+1) : n ≤ 3 := by
  by_contra hn
  have hm := mul_nonneg (show 0 ≤ r+2 by omega) (show 0 ≤ n-4 by omega)
  nlinarith only [hm, h, hr, hu]

/-- If every occupied class has deviation one, the upper vacancy row
has no integral solution even if it meets the other vacancy. -/
theorem double_gap_two_high_row (u r n k l : ℤ)
    (hu : 8 ≤ u) (hr : 4*u-6 < r)
    (hklo : -1 ≤ k) (hkhi : k ≤ 1)
    (hdeg : n+l = r+u+1)
    (hweight : l = r*(n-u+1)+3*u-3-k*n) : False := by
  by_cases hn : n ≤ u-1
  · have hm := mul_nonneg (show 0 ≤ r+1-k by omega) (show 0 ≤ u-1-n by omega)
    have hk := mul_nonneg (show 0 ≤ k+1 by omega) (show 0 ≤ u-1 by omega)
    nlinarith only [hm, hk, hdeg, hweight, hr]
  · have hm := mul_nonneg (show 0 ≤ r+1-k by omega) (show 0 ≤ n-u by omega)
    have hk := mul_nonneg (show 0 ≤ 1-k by omega) (show 0 ≤ u by omega)
    nlinarith only [hm, hk, hdeg, hweight, hu]

end Erdos552

#print axioms Erdos552.double_gap_two_factor
#print axioms Erdos552.double_gap_two_nonneg
#print axioms Erdos552.double_gap_two_parameter_bounds
#print axioms Erdos552.double_gap_two_zero_row
#print axioms Erdos552.double_gap_two_zero_cap
#print axioms Erdos552.double_gap_two_high_row
