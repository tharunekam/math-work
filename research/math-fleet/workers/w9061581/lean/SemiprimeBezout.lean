import Lean

/-! A Bézout certificate for the reduced semiprime factors in OEIS A226014. -/

namespace A226014

/-- If `a*u+b*v=1`, this supplies explicit Bézout coefficients for
`g*u*v+u+v` and `u*v`. -/
theorem reduced_factors_bezout (g u v a b : Int) (hab : a * u + b * v = 1) :
    (a ^ 2 * u + b ^ 2 * v) * (g * u * v + u + v) -
      (g * (a ^ 2 * u + b ^ 2 * v) + (a - b) ^ 2) * (u * v) = 1 := by
  calc
    _ = (a * u + b * v) ^ 2 := by grind
    _ = 1 := by rw [hab]; decide

/-- A common divisor of the reduced factors divides 1. -/
theorem reduced_common_divisor (g u v a b t : Int)
    (hab : a * u + b * v = 1) (hs : t ∣ g * u * v + u + v) (huv : t ∣ u * v) :
    t ∣ 1 := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨w, hw⟩ := huv
  refine ⟨(a ^ 2 * u + b ^ 2 * v) * s -
    (g * (a ^ 2 * u + b ^ 2 * v) + (a - b) ^ 2) * w, ?_⟩
  have h := reduced_factors_bezout g u v a b hab
  rw [hs, hw] at h
  calc
    1 = _ := h.symm
    _ = _ := by grind

end A226014

#print axioms A226014.reduced_factors_bezout
#print axioms A226014.reduced_common_divisor
