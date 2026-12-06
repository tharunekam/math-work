import Mathlib

namespace W122.ChebyshevFamilies

def coefficient (B a A b : ℤ) : ℤ :=
  A ^ 2 * b ^ 3 + 3 * B * A * b ^ 2 + 3 * (B ^ 2 - 1) * b + a

theorem regular_square (a b m : ℤ) :
    (a * m + 1) * (b * m + 1) * ((a + b + a * b * m) * m + 1) =
      ((a * m + 1) * (b * m + 1)) ^ 2 := by
  ring

theorem regular_one (B b : ℤ) :
    coefficient B 1 (B * (B ^ 2 - 4)) b =
      1 + b + b * ((B * (B ^ 2 - 4)) ^ 2 * b ^ 2 +
        3 * B * (B * (B ^ 2 - 4)) * b + 3 * B ^ 2 - 4) := by
  unfold coefficient
  ring

theorem regular_four (k b : ℤ) :
    coefficient (4 * k) 4 (4 * k * (4 * k ^ 2 - 1)) b =
      4 + b + 4 * b * (4 * (k * (4 * k ^ 2 - 1)) ^ 2 * b ^ 2 +
        12 * k * (k * (4 * k ^ 2 - 1)) * b + 12 * k ^ 2 - 1) := by
  unfold coefficient
  ring

theorem regular_eight (k b : ℤ) :
    coefficient (4 * k + 2) 8 (4 * k * (k + 1) * (2 * k + 1)) b =
      8 + b + 8 * b * (2 * (k * (k + 1) * (2 * k + 1)) ^ 2 * b ^ 2 +
        3 * (2 * k + 1) * (k * (k + 1) * (2 * k + 1)) * b +
        6 * k ^ 2 + 6 * k + 1) := by
  unfold coefficient
  ring

theorem pell_seed (B : ℤ) : B ^ 2 - (B ^ 2 - 3) * 1 ^ 2 = 3 := by
  ring

theorem pell_step (D P Q t z : ℤ)
    (hunit : P ^ 2 - D * Q ^ 2 = 1)
    (hpoint : t ^ 2 - D * z ^ 2 = 3) :
    (P * t + D * Q * z) ^ 2 - D * (Q * t + P * z) ^ 2 = 3 := by
  calc
    (P * t + D * Q * z) ^ 2 - D * (Q * t + P * z) ^ 2 =
        (P ^ 2 - D * Q ^ 2) * (t ^ 2 - D * z ^ 2) := by ring
    _ = 3 := by rw [hunit, hpoint]; norm_num

namespace Rational

def h (B a : ℚ) : ℚ := (B ^ 2 - 4) / a
def u (B a : ℚ) : ℚ := B * (B - 2) / a
def v (B a : ℚ) : ℚ := B * (B + 2) / a
def A (B a : ℚ) : ℚ := B * h B a
def t (B a b : ℚ) : ℚ := A B a * b + B
def c (B a b : ℚ) : ℚ :=
  (A B a) ^ 2 * b ^ 3 + 3 * B * A B a * b ^ 2 + 3 * (B ^ 2 - 1) * b + a

theorem fixed_u (B a : ℚ) (ha : a ≠ 0) :
    a * u B a + 1 = (B - 1) ^ 2 := by
  unfold u
  field_simp [ha] <;> ring

theorem fixed_v (B a : ℚ) (ha : a ≠ 0) :
    a * v B a + 1 = (B + 1) ^ 2 := by
  unfold v
  field_simp [ha] <;> ring

theorem fixed_h (B a : ℚ) (ha : a ≠ 0) :
    a * h B a + 1 = B ^ 2 - 3 := by
  unfold h
  field_simp [ha] <;> ring

theorem factor_u (B a b : ℚ) (ha : a ≠ 0) :
    c B a b * u B a + 1 = (b * u B a + 1) * (t B a b - 1) ^ 2 := by
  unfold c u t A h
  field_simp [ha] <;> ring

theorem factor_v (B a b : ℚ) (ha : a ≠ 0) :
    c B a b * v B a + 1 = (b * v B a + 1) * (t B a b + 1) ^ 2 := by
  unfold c v t A h
  field_simp [ha] <;> ring

theorem factor_h (B a b : ℚ) (ha : a ≠ 0) :
    c B a b * h B a + 1 = (b * h B a + 1) * ((t B a b) ^ 2 - 3) := by
  unfold c t A h
  field_simp [ha] <;> ring

theorem square_u (B a b : ℚ) (ha : a ≠ 0) :
    (a * u B a + 1) * (b * u B a + 1) * (c B a b * u B a + 1) =
      ((B - 1) * (b * u B a + 1) * (t B a b - 1)) ^ 2 := by
  rw [fixed_u B a ha, factor_u B a b ha]
  ring

theorem square_v (B a b : ℚ) (ha : a ≠ 0) :
    (a * v B a + 1) * (b * v B a + 1) * (c B a b * v B a + 1) =
      ((B + 1) * (b * v B a + 1) * (t B a b + 1)) ^ 2 := by
  rw [fixed_v B a ha, factor_v B a b ha]
  ring

theorem square_h (B a b z : ℚ) (ha : a ≠ 0)
    (hpell : (t B a b) ^ 2 - (B ^ 2 - 3) * z ^ 2 = 3) :
    (a * h B a + 1) * (b * h B a + 1) * (c B a b * h B a + 1) =
      ((B ^ 2 - 3) * (b * h B a + 1) * z) ^ 2 := by
  have hz : (t B a b) ^ 2 - 3 = (B ^ 2 - 3) * z ^ 2 := by linarith
  rw [fixed_h B a ha, factor_h B a b ha, hz]
  ring

end Rational
end W122.ChebyshevFamilies
