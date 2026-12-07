import Mathlib

namespace Fleet661

-- Research-only algebraic interfaces for the two-pin Gaussian argument.
theorem rotation_two_pin_difference {R : Type*} [CommRing R]
    (a aa a' aa' b bb c cc w ww : R) :
    ((ww*a-w*b)*(w*aa-ww*bb) -
      (ww*a-w*c)*(w*aa-ww*cc)) -
    ((ww*a'-w*b)*(w*aa'-ww*bb) -
      (ww*a'-w*c)*(w*aa'-ww*cc)) =
    -(ww^2*(a-a')*(bb-cc)+w^2*(aa-aa')*(b-c)) := by
  ring

theorem rotation_two_pin_squared_divisor {R : Type*} [CommRing R]
    (w ww da daa db dbb : R)
    (h : ww^2*da*dbb+w^2*daa*db=0) :
    w^2 ∣ ww^2*da*dbb := by
  refine ⟨-(daa*db), ?_⟩
  linear_combination h

theorem rotation_two_pin_squared_cancel {R : Type*} [CommRing R]
    (w ww x r s : R) (h : r*ww^2+s*w^2=1)
    (hd : w^2 ∣ ww^2*x) : w^2 ∣ x := by
  rcases hd with ⟨z,hz⟩
  refine ⟨r*z+s*x, ?_⟩
  calc
    x = (r*ww^2+s*w^2)*x := by rw [h, one_mul]
    _ = w^2*(r*z+s*x) := by linear_combination r*hz

theorem rotation_two_pin_spacing_witness :
    (((2:ℤ)*0+1*0)-(2*1-1*0))^2 +
      ((2*0-1*0)-(2*0+1*1))^2 =
    ((2*0+1*0)-(2*(-1)-1*0))^2 +
      ((2*0-1*0)-(2*0+1*(-1)))^2 ∧
    (((2:ℤ)*(-4)+1*3)-(2*1-1*0))^2 +
      ((2*3-1*(-4))-(2*0+1*1))^2 =
    ((2*(-4)+1*3)-(2*(-1)-1*0))^2 +
      ((2*3-1*(-4))-(2*0+1*(-1)))^2 := by
  norm_num

end Fleet661
