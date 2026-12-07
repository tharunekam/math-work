import Init

namespace E138Regularity.Higher

/-- Integer reciprocal of the density δ⁸ of the registered derivative set,
where δ = 2 ^ (-(2 ^ (2k+8))). -/
def derivativeFiberDenom (k : Nat) : Nat := 2 ^ (8 * 2 ^ (2 * k + 8))

/-- The registered density-gain reserve dominates the cost of deleting
the single zero shift in every popular derivative fiber. -/
theorem gain_denominator_pays_fibers (k : Nat) :
    4 * derivativeFiberDenom k ≤ 2 ^ (2 ^ (3 * 2 ^ (k + 7))) := by
  have k_exponent : 2 * k + 12 ≤ 3 * 2 ^ (k + 7) := by
    rw [Nat.pow_add, show 2 ^ 7 = 128 by decide]
    have hk := Nat.lt_two_pow_self (n := k)
    omega
  have bit_budget : 8 * 2 ^ (2 * k + 8) + 2 ≤ 2 ^ (2 * k + 12) := by
    rw [show 2 * k + 12 = (2 * k + 8) + 4 by omega, Nat.pow_add 2 (2 * k + 8) 4,
      show 2 ^ 4 = 16 by decide]
    have pos : 0 < 2 ^ (2 * k + 8) := Nat.pow_pos (by decide)
    omega
  have bits := Nat.le_trans bit_budget (Nat.pow_le_pow_right (by decide : 0 < 2) k_exponent)
  calc
    4 * derivativeFiberDenom k = 2 ^ (8 * 2 ^ (2 * k + 8) + 2) := by
      rw [derivativeFiberDenom, Nat.pow_add 2 (8 * 2 ^ (2 * k + 8)) 2, show 2 ^ 2 = 4 by decide, Nat.mul_comm]
    _ ≤ 2 ^ (2 ^ (3 * 2 ^ (k + 7))) := Nat.pow_le_pow_right (by decide) bits

end E138Regularity.Higher
