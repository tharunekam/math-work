import OrbitRectangleScale

namespace E138Regularity.Higher

/-- The original size reserve for every registered order pays sixteen
derivative tests and a further factor of 1024. This covers the 120
possible equal-shift pairs in a 4-by-4 grid with room for a positive
density after their removal. -/
theorem registered_gain_pays_sixteen_orbit_collisions (k : Nat) :
    1024 * (4*derivativeFiberDenom k)^16 * 2^(32*orbitCostMajorant k) ≤
      2^(2^(3*2^(k+7))) := by
  let e := 2^(2*k+8)
  let C := orbitCostMajorant k
  have scale : 24*k+334 ≤ 3*2^(k+7) := by
    rw [Nat.pow_add,show 2^7=128 by decide]
    have h := Nat.lt_two_pow_self (n:=k)
    omega
  have cost : C ≤ 2^(24*k+328) := orbitCostMajorant_bits k
  have shift : 128*e ≤ 2^(24*k+328) := by
    calc
      _ = 2^(7+(2*k+8)) := by rw [Nat.pow_add,show 2^7=128 by decide]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have floor : 42 ≤ 2^(24*k+328) := by
    calc
      42 ≤ 2^6 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have bits : 42+128*e+32*C ≤ 2^(24*k+334) := by
    rw [show 24*k+334=(24*k+328)+6 by omega,Nat.pow_add 2 (24*k+328) 6,
      show 2^6=64 by decide]
    omega
  have denom : 4*derivativeFiberDenom k=2^(2+8*e) := by
    rw [derivativeFiberDenom,Nat.pow_add 2 2,show 2^2=4 by decide]
  calc
    _ = 2^(10+(2+8*e)*16+32*C) := by
      rw [denom,Nat.pow_add 2 (10+(2+8*e)*16) (32*C),
        Nat.pow_add 2 10 ((2+8*e)*16),Nat.pow_mul 2 (2+8*e) 16,
        show 2^10=1024 by decide]
    _ = 2^(42+128*e+32*C) := by rw [show 10+(2+8*e)*16+32*C=42+128*e+32*C by omega]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_trans bits
      (Nat.pow_le_pow_right (by decide : 0<2) scale))

end E138Regularity.Higher
