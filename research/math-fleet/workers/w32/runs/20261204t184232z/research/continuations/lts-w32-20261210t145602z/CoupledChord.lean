import Mathlib

namespace Fleet661

/-- The actual squared norm at the distinguished pin of a coupled chord.
The two real coordinate pairs represent norm-one complex numbers. -/
theorem coupledChord_pin_identity (a b c d : ℝ)
    (hu : a^2+b^2=1) (hv : c^2+d^2=1) :
    (1+a*c-b*d-a)^2+(a*d+b*c-b)^2 =
      3+2*(a*c-b*d)-2*a-2*c := by
  calc
    _ = (a^2+b^2)*(c^2+d^2)+(a^2+b^2)+1+
          2*(a*c-b*d)-2*a-2*(a^2+b^2)*c := by ring
    _ = _ := by rw [hu,hv]; ring

/-- Exchanging the two binary words preserves the distinguished-pin label. -/
theorem coupledChord_pin_symmetry (a b c d : ℝ)
    (hu : a^2+b^2=1) (hv : c^2+d^2=1) :
    (1+a*c-b*d-a)^2+(a*d+b*c-b)^2 =
      (1+c*a-d*b-c)^2+(c*b+d*a-d)^2 := by
  rw [coupledChord_pin_identity a b c d hu hv,
      coupledChord_pin_identity c d a b hv hu]
  ring

/-- Two split-axis vectors attain a unit norm exactly when their
nonzero coordinates lie on opposite axes. -/
theorem coupledChord_axis_sum_unit {F : Type*} [Field F]
    (a b c d : F) (h₁ : a*b=0) (h₂ : c*d=0) :
    (a+c)*(b+d) ≠ 0 ↔ (a ≠ 0 ∧ d ≠ 0) ∨ (c ≠ 0 ∧ b ≠ 0) := by
  rcases mul_eq_zero.mp h₁ with ha | hb <;>
    rcases mul_eq_zero.mp h₂ with hc | hd <;>
    simp_all [mul_ne_zero_iff]

/-- A first-component witness and a second-component witness suffice to
find a mixed unit norm in an antipodal palette in odd characteristic. -/
theorem coupledChord_primitive_witness {F : Type*} [Field F]
    (a b c d : F) (h2 : (2:F) ≠ 0) (ha : a ≠ 0) (hd : d ≠ 0) :
    (a+a)*(b+b) ≠ 0 ∨ (c+c)*(d+d) ≠ 0 ∨ (a+c)*(b+d) ≠ 0 := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · exact Or.inr (Or.inr (by simpa [hb,hc] using mul_ne_zero ha hd))
    · right
      left
      rw [← two_mul c, ← two_mul d]
      exact mul_ne_zero (mul_ne_zero h2 hc) (mul_ne_zero h2 hd)
  · left
    rw [← two_mul a, ← two_mul b]
    exact mul_ne_zero (mul_ne_zero h2 ha) (mul_ne_zero h2 hb)

end Fleet661
