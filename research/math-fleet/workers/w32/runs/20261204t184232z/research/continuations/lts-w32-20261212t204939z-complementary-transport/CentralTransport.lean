import Mathlib

namespace Fleet661CentralTransport

/-- The reverse central-reflection edge preserves the vector exactly. -/
theorem reverse_central_vector (a b d : ℚ) : (d-b)-(d-a)=a-b := by ring

/-- A crossed witness and its first-color secant have the same residue. -/
theorem crossed_witness_residue (xk xh yh t h : ℤ)
    (he : xh-yh=t*h) : xk-yh-(xk-xh)=t*h := by
  linear_combination he

/-- Modular nonzero status of the crossed numerator reduces to the secant. -/
theorem crossed_witness_nonzero {R : Type*} [CommRing R]
    (xk xh yh : R) (he : xh-yh=0) :
    xk-yh ≠ 0 ↔ xk-xh ≠ 0 := by
  have hh : xh=yh := sub_eq_zero.mp he
  rw [hh]

/-- A small physical secant cannot contain a larger prime norm divisor. -/
theorem large_norm_divisor_impossible (p D m : ℕ)
    (hm : 0 < m) (hD : D < p) (hmD : m ≤ D) : ¬ p ∣ m := by
  intro hp
  have hle := Nat.le_of_dvd hm hp
  omega

/-- Elementary constant bound in the small-reciprocal-mass counting argument. -/
theorem mass_bad_fraction (s r w : ℝ)
    (hs : s ≤ 1/1024) (hr : r ≤ 1/1024) (hw : w ≤ 1/8) :
    2*r+128*s+s+w ≤ 1/2 := by linarith

end Fleet661CentralTransport
