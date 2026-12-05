import RotationFrequencies
import RotationSpeedGaps
import RotationExceptions

namespace Erdos132.RotationFrequencies

open scoped ComplexConjugate

/-- Squared distance between one site in each of two templates with dyadic
angular speeds is precisely the row evaluated at their common phase. -/
theorem physical_row {u : ℂ} (unit : ‖u‖=1) {i j : ℕ} (ij : i<j) (a b : ℂ) :
    ‖u^(2^i)*a-u^(2^j)*b‖^2=
      rowValue u (gap i j,(‖a‖^2+‖b‖^2,b*conj a)) := by
  have le : (2:ℕ)^i ≤ 2^j := Nat.pow_le_pow_right (by decide) ij.le
  have add : 2^i+gap i j=2^j := by unfold gap; omega
  have factor : u^(2^i)*a-u^(2^j)*b=u^(2^i)*(a-u^(gap i j)*b) := by
    rw [mul_sub,← mul_assoc,← pow_add,add]
  rw [factor,norm_mul,norm_pow,unit,one_pow,one_mul]
  have phase : ‖u^(gap i j)‖=1 := by rw [norm_pow,unit,one_pow]
  simpa only [rowValue,lengthSquare,mul_assoc] using
    RotationExceptions.rotate_norm_sq a b (u^(gap i j)) phase

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.physical_row
