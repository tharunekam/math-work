import Mathlib

namespace Fleet661

/-- Research-only: an odd prime full at both opposing points excludes a nonzero bisector offset. -/
theorem shared_full_offset {F : Type*} [Field F] (bx byy vx vy h g M : F)
    (htwo : (2 : F) ≠ 0) (hx : bx = 0) (hy : byy = 0) (hg : g = 0)
    (he : 2*(bx*vx+byy*vy) = 2*h+g*M) : h = 0 := by
  have hh : (2 : F)*h = 0 := by
    rw [hx, hy, hg] at he
    simpa using he.symm
  exact (mul_eq_zero.mp hh).resolve_left htwo

/-- Research-only: one linear residue condition determines the parameter. -/
theorem shared_full_parameter {F : Type*} [Field F] (w step t s : F)
    (hs : step ≠ 0) (ht : w+t*step=0) (hu : w+s*step=0) : t=s := by
  have hz : (t-s)*step=0 := by
    calc
      _ = (w+t*step)-(w+s*step) := by ring
      _ = 0 := by rw [ht, hu, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hs)

/-- Research-only: transfer a shared-divisor collision estimate to the palette. -/
theorem shared_full_palette (n K E M : ℝ) (hK : 0 ≤ K)
    (hE : E ≤ M) (h : n^2 ≤ K*(n+E)) : n^2 ≤ K*(n+M) :=
  le_trans h (mul_le_mul_of_nonneg_left (add_le_add_left hE n) hK)

end Fleet661
