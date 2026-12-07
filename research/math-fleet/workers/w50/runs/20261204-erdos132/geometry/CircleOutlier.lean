import Mathlib

noncomputable section

namespace Erdos132.CircleOutlier

open scoped BigOperators

/-- The three interior factors in the density comparison use the circle radius as unit. -/
theorem radicand_difference (t x : ℝ) :
    x*(4-x) - (x-(t-1)^2)*((t+1)^2-x) =
    (t^2-1)*(t^2-1-2*x) := by ring

theorem outer_overlap_sign (t x : ℝ) (ht : 1 < t)
    (hl : (t-1)^2 ≤ x) (hr : x ≤ 4) :
    0 ≤ ((x-(t-1)^2)*(x-(t^2-1)/2)*(x-4)) *
        (x*(4-x) - (x-(t-1)^2)*((t+1)^2-x)) := by
  rw [radicand_difference]
  have eqn : ((x-(t-1)^2)*(x-(t^2-1)/2)*(x-4)) *
      ((t^2-1)*(t^2-1-2*x)) =
      2*(x-(t-1)^2)*(4-x)*(t^2-1)*(x-(t^2-1)/2)^2 := by ring
  rw [eqn]
  have h1 : 0 ≤ x-(t-1)^2 := sub_nonneg.mpr hl
  have h2 : 0 ≤ 4-x := sub_nonneg.mpr hr
  have h3 : 0 ≤ t^2-1 := by nlinarith [sq_nonneg (t-1)]
  positivity

theorem inner_overlap_sign (t x : ℝ) (ht0 : 0 ≤ t) (ht : t < 1)
    (hl : (t-1)^2 < x) (hr : x < (t+1)^2) :
    0 < ((x-(t-1)^2)*((t+1)^2-x)) *
        (x*(4-x) - (x-(t-1)^2)*((t+1)^2-x)) := by
  rw [radicand_difference]
  have hx : 0 < x := lt_of_le_of_lt (sq_nonneg _) hl
  have h0 : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < 1+t by linarith)]
  have h1 : 0 < x-(t-1)^2 := sub_pos.mpr hl
  have h2 : 0 < (t+1)^2-x := sub_pos.mpr hr
  have h3 : 0 < 1-t^2+2*x := by linarith
  have e : (t^2-1)*(t^2-1-2*x) = (1-t^2)*(1-t^2+2*x) := by ring
  rw [e]
  positivity

/-- A simple zero at the left endpoint suffices since distances are nonnegative. -/
def leftWeight (S : Finset ℝ) (x : ℝ) : ℝ :=
  x * (∏ s ∈ S.erase 0, (x-s))^2

theorem leftWeight_nonneg (S : Finset ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ leftWeight S x := by
  unfold leftWeight
  exact mul_nonneg hx (sq_nonneg _)

theorem leftWeight_zero (S : Finset ℝ) {x : ℝ} (hx : x ∈ S) :
    leftWeight S x = 0 := by
  classical
  by_cases h : x = 0
  · simp [h, leftWeight]
  · have hm : x ∈ S.erase 0 := Finset.mem_erase.mpr ⟨h,hx⟩
    have hprod : (∏ s ∈ S.erase 0, (x-s)) = 0 :=
      Finset.prod_eq_zero hm (sub_self x)
    simp [leftWeight,hprod]

theorem vanishes_on_signed_atoms (S : Finset ℝ) (Q weight : ℝ → ℝ) :
    ∑ x ∈ S, weight x * (Q x * leftWeight S x) = 0 := by
  classical
  exact Finset.sum_eq_zero (fun x hx => by simp [leftWeight_zero S hx])

theorem isolated_support_bound (m s R : ℕ) (hs : s ≤ R+1) (hm : m ≤ 2*s+2) :
    m ≤ 2*R+4 := by omega

theorem several_outliers (m s J R : ℕ) (hs : s ≤ 2*J+1)
    (hJ : J ≤ R+1) (hm : m ≤ 2*s+2) : m ≤ 4*R+8 := by omega

#print axioms radicand_difference
#print axioms outer_overlap_sign
#print axioms inner_overlap_sign
#print axioms leftWeight_nonneg
#print axioms leftWeight_zero
#print axioms vanishes_on_signed_atoms
#print axioms isolated_support_bound
#print axioms several_outliers

end Erdos132.CircleOutlier
