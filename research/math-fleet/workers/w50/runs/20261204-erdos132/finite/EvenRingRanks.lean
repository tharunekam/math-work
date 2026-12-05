import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace Erdos132.EvenRingRanks

private theorem positive_left {a b : ℝ} (p : 0<a*b) (q : 0<b) : 0<a := by
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h q.le)) p

private theorem circle_gap {c : ℝ} (hc : 0<c) (one : c<1) : 0<1-c^2 := by
  nlinarith only [mul_pos (sub_pos.mpr one) (show 0<1+c by linarith)]

/-- At the Vesztergombi equality of the outer runner-up and the longest cross
distance, the inner diameter strictly dominates both next chord classes. -/
theorem outer_cross_tie {c r : ℝ} (hc : 0<c) (one : c<1) (half : 1≤2*c^2) (hr : 0<r)
    (tie : 1+r^2+2*r*c=4*c^2) :
    2*c^2-1<r ∧ r<c ∧ 1+r^2+2*r*(4*c^3-3*c)<(2*r)^2 := by
  have gap := circle_gap hc one
  have p : 0<(c-r)*(3*c+r) := by nlinarith only [tie,gap]
  have cr := positive_left p (show 0<3*c+r by linarith)
  have cubic : 0<2*c^3+4*c^2-1 := by nlinarith only [half,pow_pos hc 3]
  have factor : (r-(2*c^2-1))*(r+(2*c^2-1)+2*c)=2*(1-c)*(2*c^3+4*c^2-1) := by
    nlinarith only [tie]
  have pos : 0<(r-(2*c^2-1))*(r+(2*c^2-1)+2*c) := by
    rw [factor]
    exact mul_pos (mul_pos (by norm_num) (sub_pos.mpr one)) cubic
  have low := positive_left pos (show 0<r+(2*c^2-1)+2*c by linarith)
  have term : 0<(1-c^2)*(2*c^2-1)+2*c^3*(c-r) := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg gap.le (by linarith))
      (mul_pos (by positivity) cr)
  exact ⟨by linarith,by linarith,by nlinarith only [term,tie]⟩

/-- If the inner diameter and the longest cross length coincide, the outer
runner-up strictly dominates all remaining inner and cross lengths. -/
theorem inner_cross_tie {c r : ℝ} (hc : 0<c) (one : c<1) (half : 1≤2*c^2)
    (hr : 0<r) (rOne : r<1) (tie : 1+r^2+2*r*c=(2*r)^2) :
    c<r ∧ r*c<c ∧ 1+r^2+2*r*(4*c^3-3*c)<(2*c)^2 := by
  have gap := circle_gap hc one
  have fact : (r-c)*(3*r+c)=1-c^2 := by nlinarith only [tie]
  have prod : 0<(r-c)*(3*r+c) := fact.symm ▸ gap
  have rc := positive_left prod (show 0<3*r+c by linarith)
  have big : 1≤2*r*c := by nlinarith only [half,mul_pos rc hc]
  have improvement : 0<2*r*c*(3*r+c)-(r+c) := by
    nlinarith only [hr,mul_nonneg (sub_nonneg.mpr big) (show 0≤3*r+c by linarith)]
  have small : 0<4*(c^2-r^2+2*r*c*(1-c^2)) := by
    rw [← fact]
    nlinarith only [mul_pos rc improvement]
  exact ⟨by linarith,by nlinarith only [mul_pos (sub_pos.mpr rOne) hc],
    by nlinarith only [small,tie]⟩

/-- Equality of the outer second chord and inner diameter forces the cross
maximum to lie strictly above them, for every relative phase. -/
theorem no_triple_tie {c u : ℝ} (hc : 0<c) (one : c<1) (phase : c≤u) :
    (2*c)^2 < 1+c^2+2*c*u := by
  nlinarith only [circle_gap hc one,mul_nonneg hc.le (sub_nonneg.mpr phase)]

private theorem half_of_proper_divisor {g n : ℕ} (dvd : g∣n) (less : g<n) : 2*g≤n := by
  obtain ⟨k,rfl⟩ := dvd
  have k2 : 2≤k := by
    by_contra! small
    interval_cases k <;> simp at less
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left g k2

theorem outer_overlap_forces_divisibility {g inner outer : ℕ} (di : g∣inner) (innerPos : 0<inner)
    (excess : inner+outer < outer+2*g) : g=inner := by
  have le := Nat.le_of_dvd innerPos di
  by_contra bad
  have bound := half_of_proper_divisor di (by omega)
  omega

theorem inner_overlap_forces_equal_orders {g inner outer : ℕ} (di : g∣inner) (do' : g∣outer)
    (innerPos : 0<inner) (outerPos : 0<outer)
    (excess : inner+outer<inner/2+2*g) : g=outer ∧ g=inner := by
  have left := Nat.le_of_dvd innerPos di
  have right := Nat.le_of_dvd outerPos do'
  have go : g=outer := by
    by_contra diff
    have bound := half_of_proper_divisor do' (by omega)
    omega
  refine ⟨go,?_⟩
  by_contra diff
  have bound := half_of_proper_divisor di (by omega)
  omega

end Erdos132.EvenRingRanks
#print axioms Erdos132.EvenRingRanks.outer_cross_tie
#print axioms Erdos132.EvenRingRanks.inner_cross_tie
#print axioms Erdos132.EvenRingRanks.no_triple_tie
#print axioms Erdos132.EvenRingRanks.outer_overlap_forces_divisibility
#print axioms Erdos132.EvenRingRanks.inner_overlap_forces_equal_orders
