import Mathlib

namespace W122.ThreeFixedInputs

def third (n : ℤ) : ℤ := 24*n^2 + 12*n + 1
def height (n : ℤ) : ℤ := 288*n^2 + 192*n + 26
def productAt (n x : ℤ) : ℤ := (1+n*x)*(1+(3*n+1)*x)*(1+third n*x)

theorem at_two (n : ℤ) :
    productAt n 2 = (3*(2*n+1)*(4*n+1))^2 := by
  unfold productAt third
  ring

theorem at_three (n w : ℤ) (hw : w^2 = (6*n+1)*(9*n+4)) :
    productAt n 3 = ((6*n+2)*w)^2 := by
  unfold productAt third
  rw [mul_pow, hw]
  ring

theorem at_eight (n : ℤ) :
    productAt n 8 = ((8*n+1)*(8*(3*n+1)+1))^2 := by
  unfold productAt third
  ring

theorem at_moving (n : ℤ) :
    productAt n (height n) =
      (3*(2*n+1)*(12*n+1)*(12*n+3)*(48*n^2+28*n+3))^2 := by
  unfold productAt third height
  ring

theorem pell_change (n : ℤ) :
    (36*n+11)^2-24*((6*n+1)*(9*n+4)) = 25 := by ring

theorem pell_step (z w : ℤ) :
    (5*z+24*w)^2-24*(z+5*w)^2 = z^2-24*w^2 := by ring

theorem first_parameter :
    (6*(28:ℤ)+1)*(9*28+4) = 208^2 ∧ third 28 = 19153 ∧
      height 28 = 231194 := by norm_num [third, height]

end W122.ThreeFixedInputs
