import Mathlib

namespace Fleet661LabelFiber

variable {F : Type*} [Field F]

/-- On the zero label at a nonzero isotropic pin (u,0), the opposing
    point must be on the same isotropic line. -/
theorem zero_label_same_line (u x y : F) (hu : u ≠ 0)
    (hxy : x * y = 0) (h : (u - x) * (-y) = 0) : y = 0 := by
  rcases mul_eq_zero.mp hxy with hx | hy
  · rw [hx, sub_zero] at h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact (hu h0).elim
    · exact neg_eq_zero.mp h0
  · exact hy

/-- A nonzero label fixes the opposite residue, not merely its line. -/
theorem nonzero_label_unique (u x y x' y' k : F) (hu : u ≠ 0)
    (hk : k ≠ 0) (hxy : x * y = 0) (hxy' : x' * y' = 0)
    (h : (u - x) * (-y) = k) (h' : (u - x') * (-y') = k) :
    x = x' ∧ y = y' := by
  have hy : y ≠ 0 := by
    intro hy0
    apply hk
    simpa [hy0] using h.symm
  have hy' : y' ≠ 0 := by
    intro hy0
    apply hk
    simpa [hy0] using h'.symm
  have hx : x = 0 := (mul_eq_zero.mp hxy).resolve_right hy
  have hx' : x' = 0 := (mul_eq_zero.mp hxy').resolve_right hy'
  rw [hx, sub_zero] at h
  rw [hx', sub_zero] at h'
  refine ⟨hx.trans hx'.symm, ?_⟩
  have he : u * (-y) = u * (-y') := h.trans h'.symm
  have he' : -y = -y' := mul_left_cancel₀ hu he
  simpa using he'

/-- The cube inequality from the perimeter and distinct-edge-vector bounds. -/
theorem cube_transfer (r P D : ℝ) (hr : 0 ≤ r) (hP : 0 ≤ P) (hD : 0 ≤ D)
    (hsmall : r * Real.sqrt r ≤ 8 * P) (hlarge : P ≤ 4 * D) :
    r ^ 3 ≤ 1024 * D ^ 2 := by
  have hs : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have h1 : r * Real.sqrt r ≤ 32 * D := by linarith
  have h2 : 0 ≤ r * Real.sqrt r := mul_nonneg hr (Real.sqrt_nonneg _)
  calc
    r ^ 3 = (r * Real.sqrt r) ^ 2 := by nlinarith [congrArg (fun x : ℝ => r ^ 2 * x) hs]
    _ ≤ (32 * D) ^ 2 := by gcongr
    _ = 1024 * D ^ 2 := by ring

end Fleet661LabelFiber
