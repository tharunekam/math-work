import Mathlib

namespace Fleet661GlobalEdge

variable {F : Type*} [Field F]

/-- Opposite-axis residues are the only intersections of two translated
    isotropic cones when the shift is nonisotropic. -/
theorem opposite_shift (x y u v : F) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : x*y = 0) (h' : (x-u)*(y-v) = 0) :
    (x = u ∧ y = 0) ∨ (x = 0 ∧ y = v) := by
  rcases mul_eq_zero.mp h with hx | hy
  · right
    refine ⟨hx, ?_⟩
    rcases mul_eq_zero.mp h' with h1 | h2
    · exact (hu (by simpa [hx] using h1)).elim
    · exact sub_eq_zero.mp h2
  · left
    refine ⟨?_, hy⟩
    rcases mul_eq_zero.mp h' with h1 | h2
    · exact sub_eq_zero.mp h1
    · exact (hv (by simpa [hy] using h2)).elim

/-- A nonzero isotropic shift forces the same axis. -/
theorem same_shift (x y u : F) (hu : u ≠ 0)
    (h : x*y = 0) (h' : (x-u)*y = 0) : y = 0 := by
  rcases mul_eq_zero.mp h with hx | hy
  · rcases mul_eq_zero.mp h' with h1 | hy
    · exact (hu (by simpa [hx] using h1)).elim
    · exact hy
  · exact hy

/-- Weighted Gaussian allocation at a covered split prime. -/
theorem covered_allocation (v : ℕ) (hv : 0 < v) :
    2 + 2*(v-1) = 2*v := by omega

end Fleet661GlobalEdge
