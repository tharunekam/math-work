import FiveRealCorrespondenceNorm
import Mathlib.Tactic.NormNum

namespace BealCM.RealCorrespondence

section BoundaryIdentities
variable {R : Type*} [CommRing R]

/-- The boundary point selected by the square-root parameter lies on the Frey curve. -/
theorem boundary_point_on_curve (A B r : R) (square_root : r ^ 2 = 5) :
    (r * A) ^ 2 = freyValue A B 0 := by
  simp [freyValue, mul_pow, square_root]

/-- The affine relation vanishes at the boundary point for every second abscissa. -/
theorem boundary_correspondence_zero (A r z : R) (square_root : r ^ 2 = 5) :
    correspondence A r 0 (r * A) z = 0 := by
  dsimp [correspondence]
  linear_combination -(A * z) * square_root

/-- The second-ordinate denominator vanishes along the same boundary fibre. -/
theorem boundary_denominator_zero (A r z : R) :
    ordinateDenominator A r 0 (r * A) z = 0 := by
  dsimp [ordinateDenominator]
  ring

/-- The numerator retains a nontrivial condition along the boundary fibre. -/
theorem boundary_numerator_value (A B r z : R) (square_root : r ^ 2 = 5) :
    ordinateNumerator A B r 0 (r * A) z =
      2 * (r + 1) * (3 * B * z - 5 * A ^ 2) := by
  dsimp [ordinateNumerator]
  linear_combination -(r + 2) * A ^ 2 * square_root

theorem boundary_norm_factor_value (A r : R) (square_root : r ^ 2 = 5) :
    denominatorNormFactor A r 0 (r * A) = 2 * (5 - r) * A := by
  dsimp [denominatorNormFactor]
  linear_combination 3 * A * square_root

end BoundaryIdentities

section Domain
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- A nonzero norm factor at this boundary still leaves the displayed denominator zero. -/
theorem boundary_norm_factor_nonzero (A r : R) (square_root : r ^ 2 = 5)
    (parameter_nonzero : A ≠ 0) :
    denominatorNormFactor A r 0 (r * A) ≠ 0 := by
  have root_ne_five : r ≠ 5 := by
    intro equal
    rw [equal] at square_root
    norm_num at square_root
  rw [boundary_norm_factor_value A r square_root]
  exact mul_ne_zero
    (mul_ne_zero (by norm_num) (sub_ne_zero.mpr root_ne_five.symm))
    parameter_nonzero

end Domain

#print axioms boundary_point_on_curve
#print axioms boundary_correspondence_zero
#print axioms boundary_denominator_zero
#print axioms boundary_numerator_value
#print axioms boundary_norm_factor_value
#print axioms boundary_norm_factor_nonzero

end BealCM.RealCorrespondence
