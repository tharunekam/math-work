import Mathlib

namespace Fleet661

-- Research-only algebraic interfaces, staged uncompiled.
theorem joint_sharp_scaled_collision (W s x y : ℤ) :
    (x*W-y*(2*s))^2 + (y*W+x*(2*s))^2 =
      (x*(-W)-y*(2*s))^2 + (y*(-W)+x*(2*s))^2 := by
  ring

theorem joint_sharp_bezout_five (k : ℤ) :
    4*(100*k^2+1)-(20*k-1)*(2*(50*k^2+10*k+1)-(100*k^2+1))=5 := by
  ring

theorem joint_large_prime_split_bound
    (a0 a1 b0 b1 K : ℕ)
    (ha0 : 0 < a0 → b1 ≤ K) (ha1 : 0 < a1 → b0 ≤ K)
    (hb0 : 0 < b0 → a1 ≤ K) (hb1 : 0 < b1 → a0 ≤ K)
    (hA : 2*K < a0+a1) (hB : 2*K < b0+b1) :
    (a1 = 0 ∧ b1 = 0) ∨ (a0 = 0 ∧ b0 = 0) := by
  omega

end Fleet661
