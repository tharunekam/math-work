import Mathlib

namespace W57.ConvexCageFan

-- Scalar interface for the separating projection of two outward tracks.
theorem support_order (p q a b : ℝ)
    (hp : p ≤ a) (hab : a ≤ b) (hq : b ≤ q)
    (hstrict : p < a ∨ b < q) : p < q := by
  rcases hstrict with h | h <;> linarith

theorem swept_area_count (r area gap : ℝ)
    (harea : Real.sqrt 3 / 2 * r ≤ area) (hgap : area ≤ gap) :
    Real.sqrt 3 / 2 * r ≤ gap := le_trans harea hgap

theorem complementary_budget (D r x : ℝ)
    (hD : 0 < D)
    (hcount : Real.sqrt 3 * r ≤ 2 * D * x) :
    Real.sqrt 3 * r / (2 * D) ≤ x := by
  apply (div_le_iff₀ (by positivity : 0 < 2 * D)).2
  nlinarith

theorem single_cage_budget (D r x b ell : ℝ)
    (hcount : Real.sqrt 3 * r ≤ 2 * D * x)
    (hends : b = ell + 2 * x) :
    Real.sqrt 3 * r ≤ D * (b - ell) := by
  rw [hends]
  nlinarith

theorem independent_set_crossing_budget (ell x missing inside total : ℕ)
    (hinside : inside ≤ missing)
    (htotal : total + missing = ell * x + inside) :
    total ≤ ell * x := by
  omega

end W57.ConvexCageFan
