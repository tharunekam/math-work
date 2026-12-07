import DerivativeFiberScale

namespace E138Regularity.Higher

/-- An integer majorant for the quadratic derivative cost
2^220 (log (3 / δ))^12 at δ = 2^(-2^(2k+8)). -/
def orbitCostMajorant (k : Nat) : Nat := 2^220 * (2^(2*k+8)+2)^12

theorem orbitCostMajorant_bits (k : Nat) :
    orbitCostMajorant k ≤ 2^(24*k+328) := by
  have low : 2 ≤ 2^(2*k+8) := by
    calc
      2 = 2^1 := by decide
      _ ≤ 2^(2*k+8) := Nat.pow_le_pow_right (by decide) (by omega)
  have double : 2^(2*k+8)+2 ≤ 2^(2*k+9) := by
    rw [show 2*k+9 = (2*k+8)+1 by omega, Nat.pow_succ 2 (2*k+8)]
    omega
  calc
    _ ≤ 2^220 * (2^(2*k+9))^12 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left double _)
    _ = 2^(220+(2*k+9)*12) := by rw [Nat.pow_add 2 220 ((2*k+9)*12), Nat.pow_mul 2 (2*k+9) 12]
    _ = _ := by rw [show 220+(2*k+9)*12=24*k+328 by omega]

/-- The registered minimum size pays for four derivative correlations
and leaves a factor of 32 for removing the degenerate rectangles. -/
theorem registered_gain_pays_rectangle_collisions (k : Nat) :
    32 * (4 * derivativeFiberDenom k)^4 * 2^(8*orbitCostMajorant k) ≤
      2^(2^(3*2^(k+7))) := by
  let e := 2^(2*k+8)
  let C := orbitCostMajorant k
  have scale : 24*k+332 ≤ 3*2^(k+7) := by
    rw [Nat.pow_add, show 2^7=128 by decide]
    have h := Nat.lt_two_pow_self (n := k)
    omega
  have cost : C ≤ 2^(24*k+328) := orbitCostMajorant_bits k
  have small : 32*e ≤ 2^(24*k+328) := by
    calc
      _ = 2^(5+(2*k+8)) := by rw [Nat.pow_add, show 2^5=32 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have big : 13 ≤ 2^(24*k+328) := by
    calc
      13 ≤ 2^4 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have bits : 13 + 32*e + 8*C ≤ 2^(24*k+332) := by
    rw [show 24*k+332 = (24*k+328)+4 by omega, Nat.pow_add 2 (24*k+328) 4,
      show 2^4=16 by decide]
    omega
  have denom : 4 * derivativeFiberDenom k = 2^(2+8*e) := by
    rw [derivativeFiberDenom, Nat.pow_add 2 2, show 2^2=4 by decide]
  calc
    _ = 2^(5 + (2+8*e)*4 + 8*C) := by
      rw [denom, Nat.pow_add 2 (5+(2+8*e)*4) (8*C), Nat.pow_add 2 5 ((2+8*e)*4), Nat.pow_mul 2 (2+8*e) 4,
        show 2^5=32 by decide]
    _ = 2^(13 + 32*e + 8*C) := by rw [show 5+(2+8*e)*4+8*C=13+32*e+8*C by omega]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_trans bits
      (Nat.pow_le_pow_right (by decide : 0 < 2) scale))

end E138Regularity.Higher
