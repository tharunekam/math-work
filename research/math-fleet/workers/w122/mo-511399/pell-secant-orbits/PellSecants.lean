import Mathlib

namespace W122.PellSecants

theorem first_weighted_identity (a b e f p q x A U : ℤ)
    (hA : e * A ^ 2 = 1 + a * x) (hU : f * U ^ 2 = 1 + b * x) :
    e * (f * (q * U + p * A) * U - q) ^ 2 =
      f * p ^ 2 + (e * f * b * (q * U + p * A) ^ 2 - e * b * q ^ 2 + f * a * p ^ 2) * x := by
  calc
    _ = f * p ^ 2 * (e * A ^ 2) +
        e * (f * (q * U + p * A) ^ 2 - q ^ 2) * (f * U ^ 2 - 1) := by ring
    _ = _ := by rw [hA, hU]; ring

theorem second_weighted_identity (a b e f p q x A U : ℤ)
    (hA : e * A ^ 2 = 1 + a * x) (hU : f * U ^ 2 = 1 + b * x) :
    f * (e * (q * U + p * A) * A - p) ^ 2 =
      e * q ^ 2 + (e * f * a * (q * U + p * A) ^ 2 + e * b * q ^ 2 - f * a * p ^ 2) * x := by
  calc
    _ = e * q ^ 2 * (f * U ^ 2) +
        f * (e * (q * U + p * A) ^ 2 - p ^ 2) * (e * A ^ 2 - 1) := by ring
    _ = _ := by rw [hA, hU]; ring

theorem weighted_conic (a b e f p q x A U : ℤ)
    (hA : e * A ^ 2 = 1 + a * x) (hU : f * U ^ 2 = 1 + b * x) :
    (f * a * p * U + e * b * q * A) ^ 2 -
        e * f * a * b * (q * U + p * A) ^ 2 =
      (e * b * q ^ 2 - f * a * p ^ 2) * (b - a) := by
  calc
    _ = (e * b * q ^ 2 - f * a * p ^ 2) * (b * (e * A ^ 2) - a * (f * U ^ 2)) := by ring
    _ = _ := by rw [hA, hU]; ring

theorem pair_transport (a b x A U s t : ℤ)
    (hA : A ^ 2 = 1 + a * x) (hU : U ^ 2 = 1 + b * x)
    (hn : s ^ 2 - a * b * t ^ 2 = 1) :
    a * (s * U + b * t * A) ^ 2 - b * (a * t * U + s * A) ^ 2 = a - b := by
  calc
    _ = (s ^ 2 - a * b * t ^ 2) * (a * U ^ 2 - b * A ^ 2) := by ring
    _ = _ := by rw [hn, hA, hU]; ring

theorem regular_input (a b x : ℤ) :
    (1 + a * x) * (1 + b * x) * (1 + (a + b + a * b * x) * x) =
      ((1 + a * x) * (1 + b * x)) ^ 2 := by ring

theorem conic_step (a S Z : ℤ) :
    (2 * a * (a + 1) * S + (2 * a + 1) * Z) ^ 2 -
      a * (a + 1) * ((2 * a + 1) * S + 2 * Z) ^ 2 =
    Z ^ 2 - a * (a + 1) * S ^ 2 := by ring

theorem gap_polynomial (m h : ℤ) :
    4 * ((m ^ 2 - (h ^ 2 - 1)) ^ 3 + 4 * h ^ 2 * (m ^ 2 - (h ^ 2 - 1))) -
      (2 * m ^ 3 - 3 * (h ^ 2 - 1) * m) ^ 2 =
      (3 * (h ^ 2 - 1) ^ 2 + 16 * h ^ 2) * m ^ 2 -
        4 * (h ^ 2 - 1) * ((h ^ 2 - 1) ^ 2 + 4 * h ^ 2) := by ring

theorem published_one_eight :
    ((1 : ℕ) + 1 * 1) * (1 + 8 * 1) * (1 + 28440881 * 1) = 22626 ^ 2 ∧
    ((1 : ℕ) + 1 * 666) * (1 + 8 * 666) * (1 + 28440881 * 666) = 259474339 ^ 2 ∧
    ((1 : ℕ) + 1 * 609960) * (1 + 8 * 609960) * (1 + 28440881 * 609960) = 7185697825801 ^ 2 ∧
    ((1 : ℕ) + 1 * 3555109) * (1 + 8 * 3555109) * (1 + 28440881 * 3555109) = 101110432011030 ^ 2 ∧
    ((1 : ℕ) + 1 * 20720703) * (1 + 8 * 20720703) * (1 + 28440881 * 20720703) = 1422732513884000 ^ 2 := by
  norm_num

theorem published_five_twenty_four :
    ((1 : ℕ) + 5 * 1) * (1 + 24 * 1) * (1 + 3749 * 1) = 750 ^ 2 ∧
    ((1 : ℕ) + 5 * 7) * (1 + 24 * 7) * (1 + 3749 * 7) = 12636 ^ 2 ∧
    ((1 : ℕ) + 5 * 31) * (1 + 24 * 31) * (1 + 3749 * 31) = 116220 ^ 2 ∧
    ((1 : ℕ) + 5 * 145) * (1 + 24 * 145) * (1 + 3749 * 145) = 1172094 ^ 2 ∧
    ((1 : ℕ) + 5 * 3432) * (1 + 24 * 3432) * (1 + 3749 * 3432) = 134860439 ^ 2 := by
  norm_num

end W122.PellSecants
