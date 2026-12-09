import Mathlib

namespace Erdos552

/-- The previous exceptional-tail threshold supplies strict diagonal dominance. -/
theorem exceptional_saturated_row_lt (s k p c : ℝ)
    (hs : 0 < s) (hk : 0 < k)
    (hp : 2 * (s + 1) * p < s * k)
    (hc : 2 * c ≤ s * (s - 1))
    (hlarge : (s + 1) * s * (s - 1) ≤ k) :
    -1 + 2 * p + 2 * c < k - 1 := by
  have hpos : 0 < s + 1 := by linarith
  have hc' := mul_le_mul_of_nonneg_left hc (le_of_lt hpos)
  have hc'' : (s + 1) * (2 * c) ≤ k := by
    calc
      (s + 1) * (2 * c) ≤ (s + 1) * (s * (s - 1)) := hc'
      _ = (s + 1) * s * (s - 1) := by ring
      _ ≤ k := hlarge
  have hsum : (s + 1) * (2 * p + 2 * c) < (s + 1) * k := by
    linarith [hp, hc'', show (s + 1) * (2 * p + 2 * c) =
      2 * (s + 1) * p + (s + 1) * (2 * c) by ring,
      show (s + 1) * k = s * k + k by ring]
  have hsmall : 2 * p + 2 * c < k := lt_of_mul_lt_mul_left hsum (le_of_lt hpos)
  linarith

/-- A positive maximum coordinate cannot solve a strictly dominated row equation. -/
theorem exceptional_maximum_coordinate (k m r : ℝ)
    (hm : 0 < m) (hr : r < k - 1)
    (hrow : (k - 1) * m ≤ r * m) : False := by
  have hh := mul_lt_mul_of_pos_right hr hm
  linarith

/-- Triangle-free hosts cannot saturate when the path budget is too small. -/
theorem exceptional_triangle_free_tail (s d p c b ell : ℝ)
    (hs : 0 < s)
    (hp : 2 * (s + 1) * p < s * d)
    (hc : 2 * c ≤ s * (s - 1)) (hb : b ≤ s)
    (hlarge : (s + 1) * (s * (s - 1) + 2 * s - 2) ≤ (s + 2) * d)
    (hell : d ≤ ell) (hrow : ell ≤ p + c + b - 1) : False := by
  have hpos : 0 ≤ 2 * (s + 1) := by linarith
  have h1 := mul_le_mul_of_nonneg_left (show 2 * c + 2 * b - 2 ≤
    s * (s - 1) + 2 * s - 2 by linarith) (show 0 ≤ s + 1 by linarith)
  have h2 := mul_le_mul_of_nonneg_left (hell.trans hrow) hpos
  linarith [hp, hlarge, h1, h2,
    show (s + 1) * (2 * c + 2 * b - 2) = 2 * (s + 1) * (c + b - 1) by ring,
    show 2 * (s + 1) * (p + c + b - 1) =
      2 * (s + 1) * p + 2 * (s + 1) * (c + b - 1) by ring,
    show 2 * (s + 1) * d = s * d + (s + 2) * d by ring]

end Erdos552

#print axioms Erdos552.exceptional_saturated_row_lt
#print axioms Erdos552.exceptional_maximum_coordinate
#print axioms Erdos552.exceptional_triangle_free_tail
