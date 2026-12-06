import Mathlib.Tactic

namespace W122.Dujella

private theorem smaller_of_squares {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a ^ 2 < b ^ 2) : a < b := by
  by_contra! h
  nlinarith only [hs, mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)]

/-- The two linear inputs on the Dujella row cannot both pass at higher roots. -/
theorem joint_root_bound (u v d : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hv2 : v ^ 2 = 2 * u ^ 2 + 7)
    (hd2 : 2 * d ^ 2 = (u ^ 2) ^ 2 + 8 * u ^ 2 + 9) : u ≤ 3 := by
  by_contra! h
  have hu2 : 9 < u ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ u - 4 by omega) (show 0 ≤ u + 4 by omega)]
  have hp : (u * v) ^ 2 = u ^ 2 * (2 * u ^ 2 + 7) := by rw [mul_pow, hv2]
  have diff : (2 * d) ^ 2 - (u * v) ^ 2 = 9 * u ^ 2 + 18 := by
    nlinarith only [hd2, hp]
  have lpos : 0 < (u ^ 2 - 1) * (u ^ 2 - 9) :=
    mul_pos (by omega) (by omega)
  have hi1 : 2 * (u * v) < 3 * (u ^ 2 + 1) := by
    apply smaller_of_squares (by positivity) (by positivity)
    nlinarith only [hp, lpos]
  have lo : u * v + 3 < 2 * d := by
    apply smaller_of_squares (by positivity) (by positivity)
    nlinarith only [diff, hi1]
  have hi2 : 9 * u ^ 2 + 2 < 8 * (u * v) := by
    apply smaller_of_squares (by positivity) (by positivity)
    nlinarith only [hp, hu2, sq_nonneg (u ^ 2)]
  have hi : 2 * d < u * v + 4 := by
    apply smaller_of_squares (by positivity) (by positivity)
    nlinarith only [diff, hi2]
  omega

/-- All nonnegative integral triples satisfying the two simultaneous lift tests. -/
theorem joint_roots (u v d : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hv2 : v ^ 2 = 2 * u ^ 2 + 7)
    (hd2 : 2 * d ^ 2 = (u ^ 2) ^ 2 + 8 * u ^ 2 + 9) :
    (u = 1 ∧ v = 3 ∧ d = 3) ∨ (u = 3 ∧ v = 5 ∧ d = 9) := by
  have hu3 := joint_root_bound u v d hu hv hd hv2 hd2
  have ht : u ^ 2 ≤ 9 := by
    nlinarith only [mul_nonneg (show 0 ≤ 3 - u by omega) (show 0 ≤ 3 + u by omega)]
  have ht2 : (u ^ 2) ^ 2 ≤ 81 := by
    nlinarith only [mul_nonneg (show 0 ≤ 9 - u ^ 2 by omega) (show 0 ≤ 9 + u ^ 2 by positivity)]
  have hv6 : v < 6 := by
    apply smaller_of_squares hv (by norm_num)
    nlinarith only [hv2, ht]
  have hd10 : d < 10 := by
    apply smaller_of_squares hd (by norm_num)
    nlinarith only [hd2, ht, ht2]
  interval_cases u <;> interval_cases v <;> interval_cases d <;> norm_num at *

end W122.Dujella
