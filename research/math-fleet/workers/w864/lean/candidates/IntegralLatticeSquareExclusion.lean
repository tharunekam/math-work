import OMAStatements.S_mse_3336724
import Mathlib.Tactic

namespace MathFleet.W864

private theorem residue_separation (g r w : ℤ) (hr : 0 < r) (hrg : r < g) :
    min r (g - r) ≤ |g * w - r| := by
  by_cases hw : w ≤ 0
  · have hp : g * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by omega) hw
    rw [abs_of_nonpos (by omega : g * w - r ≤ 0)]
    exact le_trans (min_le_left _ _) (by omega)
  · have hw1 : (1 : ℤ) ≤ w := by omega
    have hp : g ≤ g * w := by
      simpa using mul_le_mul_of_nonneg_left hw1 (show 0 ≤ g by omega)
    rw [abs_of_nonneg (by omega : 0 ≤ g * w - r)]
    exact le_trans (min_le_right _ _) (by omega)

/-- An integral polynomial square-root approximation with a nonzero
residue class excludes squares throughout its certified range. -/
theorem lattice_square_exclusion
    (F R U Q : ℕ → ℤ) (g d r : ℤ) (T : ℕ)
    (hr : 0 < r) (hrg : r < g) (hd : 0 ≤ d)
    (hres : ∀ t, R t = r + g * Q t)
    (hid : ∀ t, (g * d) ^ 2 * F t = R t ^ 2 + U t)
    (hpos : ∀ t, T ≤ t → 0 < R t)
    (herr : ∀ t, T ≤ t → |U t| < min r (g - r) * R t) :
    ∀ t k : ℕ, T ≤ t → F t ≠ (k : ℤ) ^ 2 := by
  intro t k ht heq
  let z : ℤ := (g * d) * (k : ℤ)
  have hg : 0 ≤ g := by omega
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg hg hd) (by positivity)
  have hprojection : z - R t = g * (d * (k : ℤ) - Q t) - r := by
    dsimp [z]
    rw [hres]
    ring
  have hdist : min r (g - r) ≤ |z - R t| := by
    rw [hprojection]
    exact residue_separation g r _ hr hrg
  have hsq : z ^ 2 = R t ^ 2 + U t := by
    calc
      z ^ 2 = (g * d) ^ 2 * (k : ℤ) ^ 2 := by dsimp [z]; ring
      _ = R t ^ 2 + U t := by rw [← heq, hid]
  have hu : U t = (z - R t) * (z + R t) := by nlinarith only [hsq]
  have hrpos := hpos t ht
  have hsum : R t ≤ z + R t := by omega
  have hbound := mul_le_mul hdist hsum (le_of_lt hrpos) (abs_nonneg (z - R t))
  have hupper := herr t ht
  rw [hu, abs_mul, abs_of_nonneg (show 0 ≤ z + R t by omega)] at hupper
  exact (not_lt_of_ge hbound) hupper

end MathFleet.W864
