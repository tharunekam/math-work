import CubicFundamental
import CubicLift

namespace Mordell82.Cubic

/-- Integral cubic Thue equation from the positive Mordell branch. -/
theorem thue_linear_unit_unique (u v : ℤ) (h : u^3 + 3*u*v^2 - 18*v^3 = 1) :
    u = 1 ∧ v = 0 :=
  thue_unique_of_unit_certificates norm_one_unit_powers
    unitSmall_zero_quadratic_exponent unitLarge_zero_quadratic_exponent u v h

#print axioms thue_linear_unit_unique
end Mordell82.Cubic
