import Mathlib

namespace Erdos132.ThreeConsecutivePins

def spoke (x y c s : ℝ) : ℝ := (x - c) ^ 2 + (y - s) ^ 2

/-- The signed vertical projection is determined by the difference of the two outer spokes. -/
theorem outer_difference (x y c s : ℝ) :
    spoke x y c (-s) - spoke x y c s = 4 * s * y := by
  unfold spoke
  ring

/-- The three spokes determine the horizontal projection in the middle-pin frame. -/
theorem second_difference (x y c s : ℝ) (unit_circle : c ^ 2 + s ^ 2 = 1) :
    spoke x y c (-s) + spoke x y c s - 2 * spoke x y 1 0 =
      4 * (1 - c) * x := by
  unfold spoke
  linear_combination 2 * unit_circle

theorem recover_x (x y c s : ℝ) (unit_circle : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 1) :
    (spoke x y c (-s) + spoke x y c s - 2 * spoke x y 1 0) /
      (4 * (1 - c)) = x := by
  rw [second_difference x y c s unit_circle]
  have h : 4 * (1 - c) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hc.symm)
  apply (div_eq_iff h).2
  ring

theorem recover_y (x y c s : ℝ) (hs : s ≠ 0) :
    (spoke x y c (-s) - spoke x y c s) / (4 * s) = y := by
  rw [outer_difference]
  apply (div_eq_iff (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hs)).2
  ring

theorem three_spokes_injective (c s : ℝ) (unit_circle : c ^ 2 + s ^ 2 = 1)
    (hc : c ≠ 1) (hs : s ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ =>
      (spoke p.1 p.2 c (-s), spoke p.1 p.2 1 0, spoke p.1 p.2 c s)) := by
  intro p q h
  have ha := congrArg (fun a : ℝ × ℝ × ℝ => a.1) h
  have hb := congrArg (fun a : ℝ × ℝ × ℝ => a.2.1) h
  have hd := congrArg (fun a : ℝ × ℝ × ℝ => a.2.2) h
  change spoke p.1 p.2 c (-s) = spoke q.1 q.2 c (-s) at ha
  change spoke p.1 p.2 1 0 = spoke q.1 q.2 1 0 at hb
  change spoke p.1 p.2 c s = spoke q.1 q.2 c s at hd
  apply Prod.ext
  · calc
      p.1 = _ := (recover_x p.1 p.2 c s unit_circle hc).symm
      _ = _ := by rw [ha, hb, hd]
      _ = q.1 := recover_x q.1 q.2 c s unit_circle hc
  · calc
      p.2 = _ := (recover_y p.1 p.2 c s hs).symm
      _ = _ := by rw [ha, hd]
      _ = q.2 := recover_y q.1 q.2 c s hs

theorem equal_spokes_give_center (x y c s : ℝ)
    (unit_circle : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 1) (hs : s ≠ 0)
    (h₁ : spoke x y c (-s) = spoke x y 1 0)
    (h₂ : spoke x y c s = spoke x y 1 0) : x = 0 ∧ y = 0 := by
  constructor
  · have h := recover_x x y c s unit_circle hc
    rw [h₁, h₂] at h
    have hz : spoke x y 1 0 + spoke x y 1 0 - 2 * spoke x y 1 0 = 0 := by ring
    rw [hz, zero_div] at h
    exact h.symm
  · have h := recover_y x y c s hs
    rw [h₁, h₂, sub_self, zero_div] at h
    exact h.symm

#print axioms three_spokes_injective
#print axioms equal_spokes_give_center

end Erdos132.ThreeConsecutivePins
