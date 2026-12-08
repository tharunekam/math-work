import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos132.MovingPin

/-- Equality of the linear oscillation and constant terms forces both
squared radii in a moving chord to equal one. -/
theorem unit_amplitudes {x y : ℝ} (hs : x + y = 2) (hp : x * y = 1) :
    x = 1 ∧ y = 1 := by
  have hy : y = 2 - x := by linarith
  rw [hy] at hp
  have hsq : (x - 1) ^ 2 = 0 := by nlinarith [hp]
  have hz : (x - 1) * (x - 1) = 0 := by simpa [pow_two] using hsq
  have hd : x - 1 = 0 := (mul_eq_zero.mp hz).elim id id
  have hx : x = 1 := by linarith
  exact ⟨hx, by linarith⟩

/-- The quadratic Laurent coefficients of the two squared distances
to a fixed pin and to the moving pin remove the inverse mode.
The variable `inverse` represents the conjugated inverse coefficient. -/
theorem inverse_mode_zero {direct inverse : ℂ}
    (hfixed : direct * inverse = 0) (hmoving : (direct - 1) * inverse = 0) :
    inverse = 0 := by
  calc
    inverse = direct * inverse - (direct - 1) * inverse := by ring
    _ = 0 := by rw [hfixed, hmoving]; ring

def squareDistance (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- A center sharing a unit radius to three noncollinear unit pins
with the origin must be the origin. -/
theorem center_eq_origin {a b d c : ℝ × ℝ}
    (det : (b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1) ≠ 0)
    (ha : squareDistance a (0, 0) = 1) (hb : squareDistance b (0, 0) = 1)
    (hd : squareDistance d (0, 0) = 1)
    (hca : squareDistance a c = 1) (hcb : squareDistance b c = 1)
    (hcd : squareDistance d c = 1) : c = (0, 0) := by
  simp only [squareDistance, sub_zero] at ha hb hd hca hcb hcd
  have l : (b.1 - a.1) * c.1 + (b.2 - a.2) * c.2 = 0 := by nlinarith
  have m : (d.1 - a.1) * c.1 + (d.2 - a.2) * c.2 = 0 := by nlinarith
  have hx : ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) * c.1 = 0 := by
    linear_combination (d.2 - a.2) * l - (b.2 - a.2) * m
  have hy : ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) * c.2 = 0 := by
    linear_combination (b.1 - a.1) * m - (d.1 - a.1) * l
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_left det) ((mul_eq_zero.mp hy).resolve_left det)

#print axioms unit_amplitudes
#print axioms inverse_mode_zero
#print axioms center_eq_origin

end Erdos132.MovingPin
