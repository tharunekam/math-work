import Mathlib

namespace A154258.ResidueDivisors

/-- A factor pair gives the initial affine congruence in the two quotient digits. -/
theorem factor_pair_congruence (n s r u x y h : ℤ) (hs : s ≠ 0)
    (division : n = s*h+r*u) (factors : (x*s+r)*(y*s+u) = n) :
    x*u+y*r ≡ h [ZMOD s] := by
  have zero : s*(x*u+y*r+s*x*y-h) = 0 := by linear_combination factors + division
  have eq := (mul_eq_zero.mp zero).resolve_left hs
  apply Int.modEq_iff_dvd.mpr
  exact ⟨x*y, by linear_combination -eq⟩

/-- Each Euclidean update preserves the congruence with the same two digits. -/
theorem congruence_step (s x y a b c a' b' c' q : ℤ)
    (old : x*a+y*b ≡ c [ZMOD s]) (current : x*a'+y*b' ≡ c' [ZMOD s]) :
    x*(a-q*a')+y*(b-q*b') ≡ c-q*c' [ZMOD s] := by
  calc
    x*(a-q*a')+y*(b-q*b') = (x*a+y*b)-q*(x*a'+y*b') := by ring
    _ ≡ c-q*c' [ZMOD s] := old.sub (current.mul_left q)

/-- The two enclosing even convergents force both quotient digits to exceed
the scaled coefficients of the intermediate odd convergent. -/
theorem crossing_lower_bounds (s g x y a₀ b₀ a₁ b₁ a₂ b₂ : ℝ)
    (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha₀ : 0 < a₀) (hb₀ : b₀ ≤ 0) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : b₂ < 0)
    (d₀ : a₀*b₁-a₁*b₀=s) (d₂ : a₂*b₁-a₁*b₂=s)
    (left : g*s ≤ x*a₀+y*b₀) (right : x*a₂+y*b₂ ≤ -(g*s)) :
    g*b₁ ≤ x ∧ g*a₁ ≤ y := by
  constructor
  · by_contra! h
    have det := congrArg (fun t : ℝ => g*t) d₀
    nlinarith [mul_lt_mul_of_pos_right h ha₀, mul_nonpos_of_nonneg_of_nonpos hy hb₀,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg ha₁) hb₀]
  · by_contra! h
    have det := congrArg (fun t : ℝ => g*t) d₂
    nlinarith [mul_lt_mul_of_pos_right h (neg_pos.mpr hb₂), mul_nonneg hx ha₂,
      mul_nonneg (mul_nonneg hg ha₂) hb₁]

/-- The odd convergent lies in the short interval used by Lenstra's divisor test. -/
theorem odd_trace_interval (g x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : g*b ≤ x) (hy : g*a ≤ y) :
    2*g*a*b ≤ x*a+y*b ∧ g*(x*a+y*b) ≤ x*y+g^2*a*b := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hx ha, mul_le_mul_of_nonneg_right hy hb]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- The exact-square discriminant is necessary for a candidate linear trace. -/
theorem trace_discriminant (x y r u s a b c n : ℤ)
    (prod : (x*s+r)*(y*s+u)=n) (line : x*a+y*b=c) :
    (c*s+a*r+b*u)^2-4*a*b*n=(a*(x*s+r)-b*(y*s+u))^2 := by
  rw [← prod, ← line]
  ring

end A154258.ResidueDivisors
