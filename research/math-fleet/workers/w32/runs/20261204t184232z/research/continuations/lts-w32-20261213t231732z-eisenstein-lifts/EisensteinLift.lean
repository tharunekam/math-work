import Mathlib

namespace W32EisensteinLift

def hexNorm (a b : ℤ) : ℤ := a*a-a*b+b*b

theorem norm_mul (a b c d : ℤ) :
    hexNorm (a*c-b*d) (a*d+b*c-b*d) =
      hexNorm a b * hexNorm c d := by
  unfold hexNorm
  ring

theorem norm_conjugate (a b : ℤ) :
    hexNorm (a-b) (-b) = hexNorm a b := by
  unfold hexNorm
  ring

theorem norm_double (a b : ℤ) :
    hexNorm (2*a) (2*b) = 4 * hexNorm a b := by
  unfold hexNorm
  ring

theorem norm_positive_identity (a b : ℤ) :
    4 * hexNorm a b = (2*a-b)^2 + 3*b^2 := by
  unfold hexNorm
  ring

theorem palette_b2 : (19^2-3^2)/8 - 2*2 + 2 - 16*(2*1/2) = (26 : ℕ) := by decide
theorem palette_b3 : (19^3-3^3)/8 - 2*3 + 2 - 16*(3*2/2) = (802 : ℕ) := by decide
theorem palette_b4 : (19^4-3^4)/8 - 2*4 + 2 - 16*(4*3/2) = (16178 : ℕ) := by decide

end W32EisensteinLift
