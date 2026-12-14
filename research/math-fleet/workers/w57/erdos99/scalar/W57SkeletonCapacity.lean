import Mathlib

/-! Scalar interfaces for canonical skeleton exterior caps and bounded face budgets.
The geometric construction of the stable skeleton, planar faces, and packing
disks is not asserted here. -/

namespace W57.SkeletonCapacity

theorem paired_cap_product {C a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haC : a ≤ C) (hbC : b ≤ C) :
    a*b + (C-a)*(C-b) ≤ C^2 := by
  have h₁ : 0 ≤ a*(C-b) := mul_nonneg ha (sub_nonneg.mpr hbC)
  have h₂ : 0 ≤ b*(C-a) := mul_nonneg hb (sub_nonneg.mpr haC)
  nlinarith only [h₁,h₂]

/-- Numerator inequality for the angle subtended by a unit segment. -/
theorem unit_subtended_angle {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a*b ≤ a^2+b^2-1 := by
  have hab : 1 ≤ a*b := by
    nlinarith only [ha,hb,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  nlinarith only [hab,sq_nonneg (a-b)]

theorem unit_subtended_angle_eq {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : a*b = a^2+b^2-1) : a = 1 ∧ b = 1 := by
  have hab : a*b ≤ 1 := by nlinarith only [he,sq_nonneg (a-b)]
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ a by linarith)
  have h₂ := mul_le_mul_of_nonneg_right ha (show 0 ≤ b by linarith)
  constructor <;> nlinarith only [ha,hb,hab,h₁,h₂]

theorem short_face_perimeter {p ell : ℝ}
    (h : p + Real.pi * Real.sqrt 3 ≤ ell) :
    (ell ≤ 7 → p < 2) ∧ (ell ≤ 8 → p < 3) := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have ht : 5/3 < Real.sqrt 3 := by
    by_contra! ht
    have hp := mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ 5/3 + Real.sqrt 3 by positivity)
    nlinarith only [hp,hs]
  have hprod : 5 < Real.pi * Real.sqrt 3 := by
    have hp := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < Real.sqrt 3 by linarith)
    linarith only [hp,ht]
  constructor <;> intro he <;> linarith only [he,h,hprod]

theorem face_squared_capacity {m p ell : ℝ}
    (hp : 0 ≤ p) (hbudget : p + Real.pi * Real.sqrt 3 ≤ ell)
    (hpack : m * Real.pi^2 ≤ (p+Real.pi)^2) :
    m * Real.pi^2 ≤ (ell-Real.pi*Real.sqrt 3+Real.pi)^2 := by
  have hle : p+Real.pi ≤ ell-Real.pi*Real.sqrt 3+Real.pi := by linarith only [hbudget]
  have hn : 0 ≤ p+Real.pi := add_nonneg hp Real.pi_pos.le
  have hsq : (p+Real.pi)^2 ≤ (ell-Real.pi*Real.sqrt 3+Real.pi)^2 := by
    have hmul := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ (ell-Real.pi*Real.sqrt 3+Real.pi)+(p+Real.pi) by linarith only [hle,hn])
    nlinarith only [hmul]
  exact hpack.trans hsq

theorem euler_face_charge {s h e b Q : ℝ}
    (hdegree : 3*s-2*h ≤ 2*e) (hEuler : Q = 4*s-4-2*e-b) :
    Q ≤ s+2*h-b-4 := by linarith only [hdegree,hEuler]

end W57.SkeletonCapacity
