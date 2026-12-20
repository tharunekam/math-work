import AffineHalf

namespace W160DegreeTransfer

/-- Signed Schur-complement certificate for three nonnegative barycentric weights.
The pivot variable may even be arbitrary real. -/
theorem triple_slack_of_schur (a b d p q r x y z : ℝ)
    (ha : 0 < a) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : 0 ≤ a*b-p^2) (hd : 0 ≤ a*d-q^2)
    (hr : a*r+p*q ≤ 0 ∨ (a*r+p*q)^2 ≤ (a*b-p^2)*(a*d-q^2)) :
    0 ≤ a*x^2 + b*y^2 + d*z^2 - 2*p*x*y - 2*q*x*z - 2*r*y*z := by
  have h := affine_slack_nonneg (a*b-p^2) (a*d-q^2) (a*r+p*q) y z hb hd hy hz hr
  have hs := sq_nonneg (a*x-p*y-q*z)
  have hp : 0 ≤ a*(a*x^2 + b*y^2 + d*z^2 - 2*p*x*y - 2*q*x*z - 2*r*y*z) := by
    nlinarith only [h, hs]
  by_contra! hn
  exact (not_le_of_gt (mul_neg_of_pos_of_neg ha hn)) hp

end W160DegreeTransfer
