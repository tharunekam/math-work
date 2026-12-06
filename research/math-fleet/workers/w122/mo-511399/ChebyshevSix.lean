import ChebyshevFamilies

namespace W122.ChebyshevSix

def c (b : ℤ) : ℤ := 576 * b ^ 3 + 432 * b ^ 2 + 105 * b + 8
def line (b : ℤ) : ℤ := 24 * b + 10
def regular (b : ℤ) : ℤ := 72 * b ^ 2 + 54 * b + 13

theorem shift_plus (B t : ℤ) :
    (t ^ 3 - 3 * t - B) * (t + 4) + ((B - 6) * t + 4 * B) =
      ((t - B) * (t + 4) + ((B - 6) * t + 4 * B)) * (t + 3) ^ 2 := by
  ring

theorem shift_minus (B t : ℤ) :
    (t ^ 3 - 3 * t - B) * (t - 4) + ((B + 6) * t - 4 * B) =
      ((t - B) * (t - 4) + ((B + 6) * t - 4 * B)) * (t - 3) ^ 2 := by
  ring

theorem plus_divisor_identity (B t g A : ℤ) :
    (B - 6) * g * A * (t + 4) - g * A * ((B - 6) * t + 4 * B) =
      -24 * g * A := by
  ring

theorem minus_divisor_identity (B t g A : ℤ) :
    (B + 6) * g * A * (t - 4) - g * A * ((B + 6) * t - 4 * B) =
      -24 * g * A := by
  ring

theorem regular_identity (b : ℤ) :
    c b = 8 + b + 8 * b * regular b := by
  unfold c regular
  ring

theorem line_factor (b : ℤ) :
    c b * line b + 1 = (b * line b + 1) * (24 * b + 9) ^ 2 := by
  unfold c line
  ring

theorem line_square (b s : ℤ) (hs : 8 * line b + 1 = s ^ 2) :
    (8 * line b + 1) * (b * line b + 1) * (c b * line b + 1) =
      (s * (b * line b + 1) * (24 * b + 9)) ^ 2 := by
  rw [hs, line_factor]
  ring

theorem parameter_plus (k : ℤ) :
    8 * line (3 * k * (16 * k + 3)) + 1 = (3 * (32 * k + 3)) ^ 2 := by
  unfold line
  ring

theorem parameter_minus (k : ℤ) :
    8 * line (3 * k * (16 * k - 3)) + 1 = (3 * (32 * k - 3)) ^ 2 := by
  unfold line
  ring

theorem upper_multiplier_identity (b : ℤ) :
    c b = b * (24 * b + 9) ^ 2 + 24 * b + 8 := by
  unfold c
  ring

theorem short_input_gap (b : ℤ) :
    12 * (c b - b * (24 * b + 8) ^ 2) - ((24 * b + 8) ^ 2 - 1) =
      108 * b + 33 := by
  unfold c
  ring

theorem fixed_input_divisor_identity (b n d : ℤ) :
    n ^ 2 * (c b * n + d) -
      (b * n + d) *
        (576 * b ^ 2 * n ^ 2 + 432 * b * n ^ 2 - 576 * b * n * d +
          105 * n ^ 2 - 432 * n * d + 576 * d ^ 2) =
      8 * (n - 3 * d) * (n - 4 * d) * (n - 6 * d) := by
  unfold c
  ring

theorem simultaneous_quartic (b w z : ℤ)
    (hb : 64 * b = 3 * (w ^ 2 - 9))
    (hz : 11 * z ^ 2 = 12 * (4 * b + 1) ^ 2 - 1) :
    27 * w ^ 4 - 198 * w ^ 2 + 299 = 704 * z ^ 2 := by
  have h : 3 * w ^ 2 - 11 = 16 * (4 * b + 1) := by linarith
  calc
    27 * w ^ 4 - 198 * w ^ 2 + 299 = 3 * (3 * w ^ 2 - 11) ^ 2 - 64 := by ring
    _ = 3 * (16 * (4 * b + 1)) ^ 2 - 64 := by rw [h]
    _ = 64 * (12 * (4 * b + 1) ^ 2 - 1) := by ring
    _ = 704 * z ^ 2 := by rw [← hz]; ring

theorem quartic_elliptic (w z : ℤ)
    (h : 27 * w ^ 4 - 198 * w ^ 2 + 299 = 704 * z ^ 2) :
    (26136 * w * z) ^ 2 =
      (297 * w ^ 2) ^ 3 - 2178 * (297 * w ^ 2) ^ 2 + 976833 * (297 * w ^ 2) := by
  linear_combination (-970299 * w ^ 2) * h

theorem minimal_model_identity (x y : ℤ) :
    (8 * y + 4 * x + 4) ^ 2 - (4 * x + 725) ^ 3 +
      2178 * (4 * x + 725) ^ 2 - 976833 * (4 * x + 725) =
      64 * (y ^ 2 + x * y + y - x ^ 3 + x ^ 2 + 37775 * x + 867644) := by
  ring

end W122.ChebyshevSix
