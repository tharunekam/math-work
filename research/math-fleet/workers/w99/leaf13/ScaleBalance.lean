/-! Common multiplier of the two sides when the primes 23, 137 and 547
are restored to the seventh-power balance. -/

namespace MathFleet.W99

theorem scale_balance (u v x y : Nat) (h : u * 256 * x = v * 243 * y) :
    u * 2188 * (24 * (138 * (548 * x))) =
      v * 2187 * (23 * (137 * (547 * y))) := by
  calc
    _ = (u * x) * (2188 * 24 * 138 * 548) := by ac_rfl
    _ = (u * x) * (15512373 * 256) := rfl
    _ = 15512373 * (u * 256 * x) := by ac_rfl
    _ = 15512373 * (v * 243 * y) := congrArg (15512373 * ·) h
    _ = (v * y) * (15512373 * 243) := by ac_rfl
    _ = (v * y) * (2187 * 23 * 137 * 547) := rfl
    _ = _ := by ac_rfl

end MathFleet.W99

#print axioms MathFleet.W99.scale_balance
