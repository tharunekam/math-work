import Mathlib.Tactic

/-! Sharp polynomial bounds for the edit cost and obstruction count of a four-class host. -/

namespace W390FourPart

/-- At fixed total size and largest class, packing two more classes to that
same size gives the lower product bound. -/
theorem class_product_lower {a b c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (had : a ≤ d) (hbd : b ≤ d) (hcd : c ≤ d) :
    d ^ 2 * (a + b + c - 2 * d) ≤ a * b * c := by
  have ha' := sub_nonneg.mpr had
  have hb' := sub_nonneg.mpr hbd
  have hc' := sub_nonneg.mpr hcd
  calc
    _ ≤ d ^ 2 * (a + b + c - 2 * d) +
        ((d - a) * (d - b) * c + d * (d - c) * ((d - a) + (d - b))) :=
      le_add_of_nonneg_right (by positivity)
    _ = a * b * c := by ring

/-- The arithmetic-geometric mean inequality for the three smaller,
sorted classes, with a polynomial sum of nonnegative terms as certificate. -/
theorem class_product_upper {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  have hx := sub_nonneg.mpr hab
  have hy := sub_nonneg.mpr hbc
  calc
    _ ≤ 27 * (a * b * c) +
        (9 * a * ((b - a)^2 + (b - a) * (c - b) + (c - b)^2) +
          (2 * (b - a) + (c - b))^3) := le_add_of_nonneg_right (by positivity)
    _ = (a + b + c)^3 := by ring

/-- With actual class sizes, t counts edits and q counts single-edge quartets
for the one-edge base on n vertices. The inequalities also hold for real weights. -/
theorem four_class_count_bounds {a b c d n t q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (total : a + b + c + d = n)
    (cost : t = a * b * c) (quartets : q = t * d) :
    (t*n - 3*q) * q^2 ≤ t^4 ∧ 27*t^4 ≤ (t*n - q)^3 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  have ht : 0 ≤ t := by rw [cost]; positivity
  have hsum : a + b + c = n - d := by linarith
  have lo : d^2 * (n - 3*d) ≤ t := by
    calc
      _ = d^2 * (a + b + c - 2*d) := by rw [hsum]; ring
      _ ≤ a*b*c := class_product_lower hc hd (hab.trans (hbc.trans hcd)) (hbc.trans hcd) hcd
      _ = t := cost.symm
  have hi : 27*t ≤ (n-d)^3 := by
    rw [cost, ← hsum]
    exact class_product_upper ha hab hbc
  constructor
  · calc
      _ = t^3 * (d^2 * (n - 3*d)) := by rw [quartets]; ring
      _ ≤ t^3 * t := mul_le_mul_of_nonneg_left lo (pow_nonneg ht _)
      _ = t^4 := by ring
  · calc
      _ = t^3 * (27*t) := by ring
      _ ≤ t^3 * (n-d)^3 := mul_le_mul_of_nonneg_left hi (pow_nonneg ht _)
      _ = (t*n-q)^3 := by rw [quartets]; ring

/-- The dimensionless form uses t = edits/n³ and q = single-edge quartets/n⁴. -/
theorem four_class_envelope {a b c d t q : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) (hcd : c ≤ d) (total : a + b + c + d = 1)
    (cost : t = a * b * c) (quartets : q = t * d) :
    (t - 3*q) * q^2 ≤ t^4 ∧ 27*t^4 ≤ (t - q)^3 := by
  simpa only [mul_one] using four_class_count_bounds ha hab hbc hcd total cost quartets

/-- Three equal largest classes give equality in the lower polynomial.
The class proportions are (1−3d,d,d,d) for 1/4 ≤ d ≤ 1/3. -/
theorem three_largest_boundary (d : ℝ) :
    let t := (1 - 3*d) * d^2
    let q := t*d
    (t - 3*q) * q^2 = t^4 := by
  dsimp only
  ring

/-- Three equal smallest classes give equality in the upper polynomial.
The class proportions are (s,s,s,1−3s) for 0 ≤ s ≤ 1/4. -/
theorem three_smallest_boundary (s : ℝ) :
    let t := s^3
    let q := t * (1 - 3*s)
    27 * t^4 = (t - q)^3 := by
  dsimp only
  ring

end W390FourPart
