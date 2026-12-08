import Mathlib

namespace Erdos661RadialGCDResearch

/-- Elementary ordered-exponent inequality underlying gcd transfer. -/
theorem min_add_le_min_add_add (a b u v : ℕ) :
    min (a + u) (b + v) ≤ min a b + u + v := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    exact le_trans (min_le_left _ _) (by omega)
  · rw [min_eq_right h]
    exact le_trans (min_le_right _ _) (by omega)

/-- The arithmetic transfer once the divisor relation is established. -/
theorem radial_threshold (g z u v R L : ℕ)
    (h : g ≤ z * u * v) (hu : u ≤ R) (hv : v ≤ R) (hg : L ≤ g) :
    L ≤ z * R * R := by
  exact hg.trans (h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left z hu) hv))

end Erdos661RadialGCDResearch
