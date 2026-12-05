import Std

namespace DyadicForcedBlock

/-- An odd slope congruent to one and a constant congruent to three
    force the entire residue of the high-mark mask. -/
theorem mask_of_linear_equation
    (L b w m z : Int) (hL : 4 ≤ L) (hm0 : 0 ≤ m) (hm : m < L)
    (h : (3 + L * b) + (1 + L * w) * m = L * z) :
    m = L - 3 := by
  let q := z - b - w * m
  have eq : m + 3 = L * q := by
    dsimp [q]
    grind
  have L0 : 0 ≤ L := by omega
  by_cases lo : q ≤ 0
  · have bad := Int.mul_nonpos_of_nonneg_of_nonpos L0 lo
    omega
  by_cases hi : 2 ≤ q
  · have bad := Int.mul_le_mul_of_nonneg_left hi L0
    omega
  have one : q = 1 := by omega
  rw [one, Int.mul_one] at eq
  omega

/-- The bit positions are zero and each of two through R. -/
def forcedMask : Nat → Nat
  | 0 => 0
  | 1 => 1
  | r + 2 => forcedMask (r + 1) + 2 ^ (r + 2)

theorem forcedMask_add_three (r : Nat) :
    forcedMask (r + 1) + 3 = 2 ^ (r + 2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    change forcedMask (r + 1) + 2 ^ (r + 2) + 3 = 2 ^ (r + 2 + 1)
    rw [Nat.pow_succ 2 (r + 2)]
    omega

#print axioms mask_of_linear_equation
#print axioms forcedMask_add_three

end DyadicForcedBlock
