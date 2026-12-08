import CubicOrder
import CubicFundamental
import CubicLift

namespace Mordell82

theorem thue_unique (u v : ℤ) (h : u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3 = 1) :
    u = 1 ∧ v = 0 :=
  Cubic.thue_unique_of_unit_certificates Cubic.norm_one_unit_powers
    Cubic.unitSmall_zero_quadratic_exponent Cubic.unitLarge_zero_quadratic_exponent u v h

end Mordell82

#print axioms Mordell82.thue_unique
