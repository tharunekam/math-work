import Sharpness

namespace EightSharpness

def xCoord : P → ℤ := ![0,3,5,6,7,8,12,15]
def yCoord : P → ℤ := ![0,14,3,4,1,7,2,2]

def determinant (a b c : P) : ℤ :=
  (xCoord b-xCoord a)*(yCoord c-yCoord a) -
    (yCoord b-yCoord a)*(xCoord c-xCoord a)

theorem ordered_coordinates : StrictMono xCoord := by
  have table : ∀ a b : P, a<b → xCoord a < xCoord b := by decide +kernel
  intro a b hab
  exact table a b hab

theorem integer_realization : ∀ a b c : P, a<b → b<c →
    determinant a b c ≠ 0 ∧ decide (0 < determinant a b c) = sign a b c := by decide +kernel

end EightSharpness

#print axioms EightSharpness.integer_realization
