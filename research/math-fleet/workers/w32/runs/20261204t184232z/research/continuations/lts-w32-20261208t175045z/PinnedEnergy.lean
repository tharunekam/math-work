import Mathlib

namespace Fleet661

/-- Research-only: divide the bisector identity by the common factor. -/
theorem energy_line_identity (ax ay bx byy dx dy k : ℤ)
    (h : (bx-ax)^2+(byy-ay)^2 =
      (bx-k*dx-ax)^2+(byy-k*dy-ay)^2)
    (hk : k ≠ 0) :
    2*(bx*dx+byy*dy)=2*(ax*dx+ay*dy)+k*(dx^2+dy^2) := by
  have hmul : k*(2*(bx*dx+byy*dy)-
      (2*(ax*dx+ay*dy)+k*(dx^2+dy^2))) = 0 := by
    calc
      _ = (bx-ax)^2+(byy-ay)^2 -
          ((bx-k*dx-ax)^2+(byy-k*dy-ay)^2) := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hmul with hzero | hzero
  · exact False.elim (hk hzero)
  · exact sub_eq_zero.mp hzero

/-- A nonzero offset cannot hold on a whole line through the origin. -/
theorem energy_nonzero_offset {F : Type*} [Field F]
    (u v x y c t s : F) (hc : c ≠ 0)
    (ht : u*(t*x)+v*(t*y)=c)
    (hs : u*(s*x)+v*(s*y)=c) : t=s := by
  have hneq : u*x+v*y ≠ 0 := by
    intro hz
    apply hc
    calc
      c = u*(t*x)+v*(t*y) := ht.symm
      _ = t*(u*x+v*y) := by ring
      _ = 0 := by rw [hz, mul_zero]
  have hz : (t-s)*(u*x+v*y)=0 := by
    calc
      _ = (u*(t*x)+v*(t*y))-(u*(s*x)+v*(s*y)) := by ring
      _ = 0 := by rw [ht, hs, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hneq)

/-- Substitute a proved ordered-energy upper bound in a palette inequality. -/
theorem energy_palette_transfer (n K E M : ℝ)
    (hK : 0 ≤ K) (hE : E ≤ M) (h : n^2 ≤ K*(n+E)) :
    n^2 ≤ K*(n+M) :=
  le_trans h (mul_le_mul_of_nonneg_left (add_le_add_left hE n) hK)

end Fleet661
