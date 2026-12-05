import Mathlib

namespace Fleet661

/-- Two equal affine residues force the difference to vanish modulo the modulus. -/
theorem affine_residue_difference (p a b r : ℤ) (ha : a % p = r) (hb : b % p = r) :
    (a - b) % p = 0 := by
  rw [Int.sub_emod, ha, hb, sub_self, Int.zero_emod]

/-- The norm factorization at an isotropic residue. -/
theorem affine_split_norm_factor (x y r : ℤ) :
    x^2 + y^2 = (x+r*y)*(x-r*y) + (r^2+1)*y^2 := by ring

end Fleet661
