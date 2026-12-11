import Mathlib

namespace W57.SplitExteriorDual

-- Scalar interface to the vector circulation / quotient rank proof.
theorem connected_quotient_budget (e v h d : ℕ)
    (he : 0 < e) (hh : h ≤ v)
    (hd : d + 2 * (v - h) = 2 * e)
    (hpos : 0 < d → d + 1 ≤ e) :
    e + 1 ≤ 2 * (v - h) := by
  by_cases hz : d = 0
  · omega
  · have hp := hpos (by omega)
    omega

theorem gap_neighbor_budget (f q e p E : ℕ)
    (hp : p = 4 * f + E)
    (hi : e + 3 ≤ 2 * f) (hep : e ≤ p)
    (hall : p - e + 3 ≤ 2 * (f + q)) :
    E + 6 ≤ 2 * q := by
  omega

theorem quotient_gap_budget (f q h e p E : ℕ)
    (hp : p = 4 * f + E)
    (hi : e + 3 ≤ 2 * f) (hep : e ≤ p)
    (hh : h ≤ q)
    (hall : p - e + 1 ≤ 2 * (f + q - h)) :
    E + 4 ≤ 2 * (q - h) := by
  omega

theorem single_cage_distinct_gaps (ell f q internal : ℕ)
    (hf : 0 < f) (hp : ell = internal + q)
    (hi : internal + 1 ≤ f) :
    ell + 1 ≤ f + q := by
  omega

theorem one_exterior_track_connects (h : ℕ)
    (hh : 1 ≤ h) (hb : 2 ≤ 2 * (2 - h)) :
    h = 1 := by
  omega

end W57.SplitExteriorDual
