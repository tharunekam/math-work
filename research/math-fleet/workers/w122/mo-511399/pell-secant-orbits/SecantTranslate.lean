import Mathlib

namespace W122.SecantTranslate

theorem symmetric_numerator (d e f h : ℤ) (hy : h ^ 2 = d * e * f) :
    (d * (e + f + 1 - d) - 2 * h) ^ 2 - d * (d + e + f - 1 - 2 * h) ^ 2 =
      d * (d - 1) * ((d + e + f - 1) ^ 2 - 4 * (d * e + d * f + e * f) + 8 * h) := by
  linear_combination (4 - 4 * d) * hy

theorem difference_factorization (d e f h : ℤ) (hy : h ^ 2 = d * e * f) :
    d * e * (h * (d + e + f + 1) - (d * e + d * f + e * f + h ^ 2)) =
      (h - d) * (h - e) * (h - d * e) := by
  linear_combination (d + e - h) * hy

theorem first_divisor_remainder (m r s : ℤ) :
    m * (m + r) * (m + s) - r * s * (2 * m + r + s) =
      (m ^ 2 - r * s) * (m + r + s) := by ring

theorem first_resultant (m r s : ℤ) :
    (2 * m + r + s) * (2 * m - r - s) =
      4 * (m ^ 2 - r * s) - (r - s) ^ 2 := by ring

theorem second_resultant (a b x : ℤ) :
    (a + b + 2 * a * b * x) ^ 2 - 4 * a * b * (1 + a * x) * (1 + b * x) =
      (a - b) ^ 2 := by ring

theorem coefficient_bound_identity (x B w : ℤ) :
    (((4 * x + 2) * B + w) - B) ^ 2 - 4 * x * B * ((4 * x + 2) * B + w) =
      B ^ 2 + (4 * x + 2) * B * w + w ^ 2 := by ring

theorem square_first_middle (a n H : ℤ) (h : a * H = n ^ 2) :
    1 + ((a + 1) * (n ^ 2) ^ 2 - 1) * H =
      (n ^ 2 + 1) * (1 + (a + 1) * H * (n ^ 2 - 1)) := by
  linear_combination h

end W122.SecantTranslate
