import Mathlib

namespace W57.FullCardinalityFaceBudget

/-- Scalar Euler and crossing-row accounting; geometric rank hypotheses are separate. -/
theorem quotient_face_budget (h g m mi b E : ℕ)
    (hg : g ≤ h) (he : b + E + 2*m + 4 = 4*h)
    (hr : 2*g + mi ≤ m + 1) :
    b + E + 2*mi + 2 ≤ 4*(h-g) := by
  omega

theorem single_component_budget (h k m b E : ℕ)
    (hk : h ≤ k+1) (he : b+E+2*m+4=4*h) :
    b+E ≤ 4*k := by
  omega

theorem face_incidence_budget (b E k p : ℕ)
    (he : b+E ≤ 4*k) (hp : p ≤ b+5*E) :
    p ≤ 20*k := by
  omega

theorem matching_interface (n t r o x P : ℕ)
    (hn : n < 12*t) (ht : t = r+o+x) (hx : x ≤ P) :
    n < 12*(r+o+P) := by
  omega

/-- The algebraic radial inequality underlying the sixty-degree face bound. -/
theorem radial_bound (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a*b+1 ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem radial_equality (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : a*b+1 = a^2+b^2) : a=1 ∧ b=1 := by
  have hs : a+b ≤ 2 := by
    nlinarith [sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  constructor <;> linarith

theorem eroded_capacity (f l c L : ℝ) (hc : 0 ≤ c)
    (hcl : c ≤ l) (hl : l ≤ L) (hf : f ≤ (l-c)^2) :
    f ≤ L*l := by
  have h0 : 0 ≤ l := le_trans hc hcl
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hcl),
    mul_nonneg (sub_nonneg.mpr hl) h0]

end W57.FullCardinalityFaceBudget
