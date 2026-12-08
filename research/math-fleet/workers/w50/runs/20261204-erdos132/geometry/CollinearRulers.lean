import Mathlib

namespace Erdos132.CollinearRulers

theorem pin_difference (a b x h : ℝ) :
    ((x-a)^2+h)-((x-b)^2+h)+b^2-a^2=2*(b-a)*x := by ring

theorem squared_height (a b x h : ℝ) :
    ((x-a)^2+h)*(2*(b-a))^2 -
      ((((x-a)^2+h)-((x-b)^2+h)+b^2-a^2)-a*(2*(b-a)))^2 =
      h*(2*(b-a))^2 := by ring

theorem third_spoke (a b c x h : ℝ) :
    2*(b-a)*(((x-a)^2+h)+c^2-a^2-((x-c)^2+h)) -
      2*(((x-a)^2+h)-((x-b)^2+h)+b^2-a^2)*(c-a)=0 := by ring

theorem equal_spoke_midpoint {a b x h : ℝ} (ne : a ≠ b)
    (eq : (x-a)^2+h=(x-b)^2+h) : 2*x=a+b := by
  have z : (b-a)*(2*x-a-b)=0 := by linear_combination eq
  have t := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr ne.symm)
  linarith

theorem conjugate_pin_line {x y u v a b p q c d : ℝ}
    (one : (x-u)^2+(y-v)^2=(a-u)^2+(b-v)^2)
    (two : (x-p)^2+(y-q)^2=(a-p)^2+(b-q)^2)
    (dx : c=u-p) (dy : d=v-q) : (x-a)*c+(y-b)*d=0 := by
  rw [dx,dy]
  linear_combination (1/2 : ℝ) * two - (1/2 : ℝ) * one

#print axioms pin_difference
#print axioms squared_height
#print axioms third_spoke
#print axioms equal_spoke_midpoint
#print axioms conjugate_pin_line

end Erdos132.CollinearRulers
