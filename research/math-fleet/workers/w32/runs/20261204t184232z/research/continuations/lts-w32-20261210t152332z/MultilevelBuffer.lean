namespace Fleet661

/-- The nonzero split component of a fixed pin decodes the opposite
component of a cross-copy endpoint. -/
theorem multilevel_buffer_decode {F : Type*} [Field F]
    (a u v b c : F) (ha : a ≠ 0) (hu : u ≠ 0)
    (h : (u*b)*(a*v) = (u*c)*(a*v)) (hv : v ≠ 0) : b = c := by
  have hh : (u*(a*v))*(b-c) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (mul_ne_zero hu (mul_ne_zero ha hv)))

/-- Three corners of an axis-aligned unit square force its circle
center to be the half-integral midpoint. -/
theorem multilevel_three_corner_center (x y : ℝ)
    (h₁ : x^2+y^2 = (x-1)^2+y^2)
    (h₂ : x^2+y^2 = x^2+(y-1)^2) : 2*x=1 ∧ 2*y=1 := by
  constructor <;> nlinarith only [h₁,h₂]

/-- A distinct prime-power gap is recovered by truncating the valuation. -/
theorem multilevel_gap_decode (c d v : ℕ) (hd : d ≤ c)
    (h : if d = 0 then c ≤ v else v = c-d) : c - min c v = d := by
  by_cases hz : d = 0
  · subst d
    simp only [if_pos rfl] at h
    rw [min_eq_left h, Nat.sub_self]
  · rw [if_neg hz] at h
    rw [h, min_eq_right (Nat.sub_le _ _)]
    omega

end Fleet661
