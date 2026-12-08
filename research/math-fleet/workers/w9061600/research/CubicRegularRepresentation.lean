import CubicOrder
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! A second proof of norm multiplicativity from the integral regular representation. -/

namespace Mordell82.Cubic

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℤ

/-- Columns give multiplication on 1, t, t² in the quotient t³+3t=18. -/
def regular (z : Cubic) : Mat3 :=
  !![z.a, 18*z.c, 18*z.b;
     z.b, z.a-3*z.c, 18*z.c-3*z.b;
     z.c, z.b, z.a-3*z.c]

theorem regular_injective : Function.Injective regular := by
  intro x y eq
  apply Cubic.ext
  · simpa [regular] using congrArg (fun m : Mat3 => m 0 0) eq
  · simpa [regular] using congrArg (fun m : Mat3 => m 1 0) eq
  · simpa [regular] using congrArg (fun m : Mat3 => m 2 0) eq

theorem regular_mul (x y : Cubic) : regular (x*y) = regular x * regular y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [regular,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem det_regular (z : Cubic) : (regular z).det = norm z := by
  rw [Matrix.det_fin_three]
  simp [regular,norm] <;> ring

/-- The determinant argument is independent of the direct degree-six ring
normalization used in the initial cubic order file. -/
theorem norm_mul_by_determinant (x y : Cubic) : norm (x*y) = norm x * norm y := by
  simpa only [← regular_mul,det_regular] using Matrix.det_mul (regular x) (regular y)

end Mordell82.Cubic

#print axioms Mordell82.Cubic.regular_injective
#print axioms Mordell82.Cubic.regular_mul
#print axioms Mordell82.Cubic.det_regular
#print axioms Mordell82.Cubic.norm_mul_by_determinant
