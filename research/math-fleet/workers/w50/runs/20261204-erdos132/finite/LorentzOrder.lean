import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace Erdos132.LorentzOrder

/-- This is the squared spacelike interval in the two null coordinates. -/
def value {α : Type*} (f g : α → ℝ) (x y : α) : ℝ :=
  (f y-f x)*(g y-g x)

theorem symmetric {α : Type*} (f g : α → ℝ) (x y : α) :
    value f g x y=value f g y x := by unfold value; ring

theorem first_ne {α : Type*} {f g : α → ℝ} {x y : α}
    (positive : 0<value f g x y) : f x≠f y := by
  intro same
  simp [value,same] at positive

theorem second_lt {α : Type*} {f g : α → ℝ} {x y : α}
    (positive : 0<value f g x y) (less : f x<f y) : g x<g y := by
  by_contra! rev
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr less.le) (sub_nonpos.mpr rev))) positive

/-- Holding the left endpoint fixed strictly increases the squared
spacelike interval along any finite all-spacelike configuration. -/
theorem strict_right {α : Type*} {f g : α → ℝ} {o a b : α}
    (oa : f o<f a) (ab : f a<f b)
    (pos₁ : 0<value f g o a) (pos₂ : 0<value f g a b) :
    value f g o a<value f g o b := by
  have left := second_lt pos₁ oa
  have right := second_lt pos₂ ab
  unfold value
  exact (mul_lt_mul_of_pos_right (sub_lt_sub_right ab _) (sub_pos.mpr left)).trans
    (mul_lt_mul_of_pos_left (sub_lt_sub_right right _) (sub_pos.mpr (oa.trans ab)))

end Erdos132.LorentzOrder

#print axioms Erdos132.LorentzOrder.symmetric
#print axioms Erdos132.LorentzOrder.first_ne
#print axioms Erdos132.LorentzOrder.second_lt
#print axioms Erdos132.LorentzOrder.strict_right
