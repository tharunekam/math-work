import Mathlib

namespace Fleet661ClusterErasure

/-- Exact reciprocal-shell identity after clearing denominators. -/
theorem shell_identity (ax ay bx by : ℚ)
    (h : (3*bx-ax)^2+(3*by-ay)^2=4*(ax^2+ay^2)) :
    (ax+bx)^2+(ay+by)^2=4*(bx^2+by^2) := by
  nlinarith [h]

/-- The unique Gaussian quotient two is incompatible with same-sign
    nonzero imaginary coordinates. -/
theorem same_sign_no_full_erasure (ay by : ℝ)
    (ha : 0 ≤ ay) (hb : 0 < by) : ay ≠ -3*by := by
  intro h
  linarith

/-- Local multiplicative bound for common erased divisors.
    The relation l*g=e*f and l≤Q is the lcm/gcd identity. -/
theorem common_erasure_budget (Q e f g l h : ℝ)
    (hQ : 0 < Q) (hh : 0 < h) (hg : 0 ≤ g)
    (he : Q ≤ e*h) (hf : Q ≤ f*h)
    (he0 : 0 ≤ e) (hf0 : 0 ≤ f)
    (hl : l ≤ Q) (hid : l*g=e*f) :
    Q ≤ g*h^2 := by
  have h1 : Q*Q ≤ (e*h)*(f*h) :=
    mul_le_mul he hf (le_of_lt hQ) (mul_nonneg he0 (le_of_lt hh))
  have h2 : l*g ≤ Q*g := mul_le_mul_of_nonneg_right hl hg
  have h3 : Q*Q ≤ Q*(g*h^2) := calc
    Q*Q ≤ (e*h)*(f*h) := h1
    _ = (e*f)*h^2 := by ring
    _ = (l*g)*h^2 := by rw [hid]
    _ ≤ (Q*g)*h^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg h)
    _ = Q*(g*h^2) := by ring
  exact (mul_le_mul_left hQ).mp h3

/-- A nonzero same-sign target cannot satisfy both linear full erasures. -/
theorem both_erased_zero (ay by : ℚ)
    (h1 : ay = -3*by) (h2 : by = -3*ay) : ay=0 ∧ by=0 := by
  constructor <;> linarith

end Fleet661ClusterErasure
