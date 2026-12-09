import Mathlib

namespace Erdos132.ThreeMatchingSpokeGap

abbrev Vector := ℝ × ℝ

private theorem ordered_determinant_bound {a b c d x : ℝ}
    (a_nonnegative : 0 ≤ a) (b_nonnegative : 0 ≤ b)
    (c_nonnegative : 0 ≤ c) (d_nonnegative : 0 ≤ d)
    (first_norm : a^2+b^2 = x) (second_norm : c^2+d^2 = x)
    (ordered : a ≤ c) (horizontal_bound : c^2 ≤ (49:ℝ)/64) :
    (a*d-b*c)^2 ≤ (49:ℝ)/64*x := by
  have first_square : a^2 ≤ c^2 := by
    have product := mul_nonneg (sub_nonneg.mpr ordered)
      (add_nonneg c_nonnegative a_nonnegative)
    nlinarith only [product]
  have vertical_order : d ≤ b := by
    by_contra! contrary
    have positive := mul_pos (sub_pos.mpr contrary)
      (show 0 < d+b by linarith only [contrary, b_nonnegative])
    nlinarith only [positive, first_norm, second_norm, first_square]
  have cross_order : a*d ≤ b*c := by
    calc
      a*d ≤ c*d := mul_le_mul_of_nonneg_right ordered d_nonnegative
      _ ≤ c*b := mul_le_mul_of_nonneg_left vertical_order c_nonnegative
      _ = b*c := by ring
  have cross_nonnegative : 0 ≤ b*c := mul_nonneg b_nonnegative c_nonnegative
  have determinant_square : (b*c-a*d)^2 ≤ (b*c)^2 := by
    have product := mul_nonneg (mul_nonneg a_nonnegative d_nonnegative)
      (show 0 ≤ 2*(b*c)-a*d by linarith only [cross_order, cross_nonnegative])
    nlinarith only [product]
  have vertical_square : b^2 ≤ x := by
    nlinarith only [first_norm, sq_nonneg a]
  have product := mul_le_mul horizontal_bound vertical_square
    (sq_nonneg b) (by norm_num : (0:ℝ) ≤ 49/64)
  nlinarith only [determinant_square, product]

/-- Equal-length vectors in one quadrant have a bounded determinant when
both horizontal components are bounded. -/
theorem quadrant_determinant_bound {a b c d x : ℝ}
    (a_nonnegative : 0 ≤ a) (b_nonnegative : 0 ≤ b)
    (c_nonnegative : 0 ≤ c) (d_nonnegative : 0 ≤ d)
    (first_norm : a^2+b^2 = x) (second_norm : c^2+d^2 = x)
    (first_bound : a^2 ≤ (49:ℝ)/64) (second_bound : c^2 ≤ (49:ℝ)/64) :
    (a*d-b*c)^2 ≤ (49:ℝ)/64*x := by
  rcases le_total a c with order | order
  · exact ordered_determinant_bound a_nonnegative b_nonnegative c_nonnegative
      d_nonnegative first_norm second_norm order second_bound
  · have swapped := ordered_determinant_bound c_nonnegative d_nonnegative a_nonnegative
      b_nonnegative second_norm first_norm order first_bound
    nlinarith only [swapped]

private theorem quadrant_impossible {a b c d x : ℝ}
    (a_nonnegative : 0 ≤ a) (b_nonnegative : 0 ≤ b)
    (c_nonnegative : 0 ≤ c) (d_nonnegative : 0 ≤ d)
    (first_norm : a^2+b^2 = x) (second_norm : c^2+d^2 = x)
    (first_bound : a^2 ≤ (49:ℝ)/64) (second_bound : c^2 ≤ (49:ℝ)/64)
    (dot_bound : a*c+b*d ≤ 2-x) (lower : (5:ℝ)/4 ≤ x) : False := by
  have determinant := quadrant_determinant_bound a_nonnegative b_nonnegative
    c_nonnegative d_nonnegative first_norm second_norm first_bound second_bound
  have dot_nonnegative : 0 ≤ a*c+b*d :=
    add_nonneg (mul_nonneg a_nonnegative c_nonnegative)
      (mul_nonneg b_nonnegative d_nonnegative)
  have dot_square : (a*c+b*d)^2 ≤ (2-x)^2 := by
    have product := mul_nonneg (sub_nonneg.mpr dot_bound)
      (show 0 ≤ (2-x)+(a*c+b*d) by linarith only [dot_bound, dot_nonnegative])
    nlinarith only [product]
  have gram : (a*c+b*d)^2+(a*d-b*c)^2 = x^2 := by
    calc
      _ = (a^2+b^2)*(c^2+d^2) := by ring
      _ = x^2 := by rw [first_norm, second_norm]; ring
  nlinarith only [determinant, dot_square, gram, lower]

private theorem projection_bound {a x : ℝ}
    (lower : (5:ℝ)/4 ≤ x) (bound : |a| ≤ (3-x)/2) :
    a^2 ≤ (49:ℝ)/64 := by
  have interval := abs_le.mp bound
  have product := mul_nonneg
    (show 0 ≤ (7:ℝ)/8-a by linarith only [lower, interval.2])
    (show 0 ≤ (7:ℝ)/8+a by linarith only [lower, interval.1])
  nlinarith only [product]

/-- Three direction vectors in the upper half-plane force the strict
diameter ratio bound by putting two of them in the same quadrant. -/
theorem upper_half_plane_gap {a b c d e f x : ℝ}
    (b_nonnegative : 0 ≤ b) (d_nonnegative : 0 ≤ d) (f_nonnegative : 0 ≤ f)
    (first_norm : a^2+b^2 = x) (second_norm : c^2+d^2 = x)
    (third_norm : e^2+f^2 = x)
    (first_projection : |a| ≤ (3-x)/2)
    (second_projection : |c| ≤ (3-x)/2)
    (third_projection : |e| ≤ (3-x)/2)
    (first_dot : a*c+b*d ≤ 2-x)
    (second_dot : a*e+b*f ≤ 2-x)
    (third_dot : c*e+d*f ≤ 2-x) : x < (5:ℝ)/4 := by
  by_contra! lower
  have first_bound := projection_bound lower first_projection
  have second_bound := projection_bound lower second_projection
  have third_bound := projection_bound lower third_projection
  by_cases first_sign : 0 ≤ a
  · by_cases second_sign : 0 ≤ c
    · exact quadrant_impossible first_sign b_nonnegative second_sign d_nonnegative
        first_norm second_norm first_bound second_bound first_dot lower
    · by_cases third_sign : 0 ≤ e
      · exact quadrant_impossible first_sign b_nonnegative third_sign f_nonnegative
          first_norm third_norm first_bound third_bound second_dot lower
      · apply quadrant_impossible (a := -c) (b := d) (c := -e) (d := f)
          (by linarith only [second_sign]) d_nonnegative
          (by linarith only [third_sign]) f_nonnegative
        · simpa only [neg_sq] using second_norm
        · simpa only [neg_sq] using third_norm
        · simpa only [neg_sq] using second_bound
        · simpa only [neg_sq] using third_bound
        · simpa only [neg_mul_neg] using third_dot
        · exact lower
  · by_cases second_sign : 0 ≤ c
    · by_cases third_sign : 0 ≤ e
      · exact quadrant_impossible second_sign d_nonnegative third_sign f_nonnegative
          second_norm third_norm second_bound third_bound third_dot lower
      · apply quadrant_impossible (a := -a) (b := b) (c := -e) (d := f)
          (by linarith only [first_sign]) b_nonnegative
          (by linarith only [third_sign]) f_nonnegative
        · simpa only [neg_sq] using first_norm
        · simpa only [neg_sq] using third_norm
        · simpa only [neg_sq] using first_bound
        · simpa only [neg_sq] using third_bound
        · simpa only [neg_mul_neg] using second_dot
        · exact lower
    · apply quadrant_impossible (a := -a) (b := b) (c := -c) (d := d)
        (by linarith only [first_sign]) b_nonnegative
        (by linarith only [second_sign]) d_nonnegative
      · simpa only [neg_sq] using first_norm
      · simpa only [neg_sq] using second_norm
      · simpa only [neg_sq] using first_bound
      · simpa only [neg_sq] using second_bound
      · simpa only [neg_mul_neg] using first_dot
      · exact lower

private noncomputable def orient (p : Vector) : Vector := by
  classical
  exact if 0 ≤ p.2 then p else (-p.1, -p.2)

private theorem orient_vertical (p : Vector) : 0 ≤ (orient p).2 := by
  classical
  by_cases sign : 0 ≤ p.2
  · simpa [orient, sign] using sign
  · simp only [orient, sign, if_false]
    linarith only [sign]

private theorem orient_horizontal (p : Vector) : |(orient p).1| = |p.1| := by
  classical
  by_cases sign : 0 ≤ p.2 <;> simp [orient, sign]

private theorem orient_norm (p : Vector) :
    (orient p).1^2+(orient p).2^2 = p.1^2+p.2^2 := by
  classical
  by_cases sign : 0 ≤ p.2 <;> simp [orient, sign]

private theorem orient_dot (p q : Vector) :
    |(orient p).1*(orient q).1+(orient p).2*(orient q).2| =
      |p.1*q.1+p.2*q.2| := by
  classical
  by_cases first : 0 ≤ p.2 <;> by_cases second : 0 ≤ q.2 <;>
    simp [orient, first, second, neg_mul, mul_neg, ← neg_add, abs_neg]

/-- Three equal-length unoriented vectors with the indicated projection and
pairwise scalar-product bounds satisfy x < 5/4. -/
theorem three_directions_gap (p q r : Vector) {x : ℝ}
    (first_norm : p.1^2+p.2^2 = x) (second_norm : q.1^2+q.2^2 = x)
    (third_norm : r.1^2+r.2^2 = x)
    (first_projection : |p.1| ≤ (3-x)/2)
    (second_projection : |q.1| ≤ (3-x)/2)
    (third_projection : |r.1| ≤ (3-x)/2)
    (first_dot : |p.1*q.1+p.2*q.2| ≤ 2-x)
    (second_dot : |p.1*r.1+p.2*r.2| ≤ 2-x)
    (third_dot : |q.1*r.1+q.2*r.2| ≤ 2-x) : x < (5:ℝ)/4 := by
  apply upper_half_plane_gap
    (a := (orient p).1) (b := (orient p).2)
    (c := (orient q).1) (d := (orient q).2)
    (e := (orient r).1) (f := (orient r).2)
    (orient_vertical p) (orient_vertical q) (orient_vertical r)
  · simpa only [orient_norm] using first_norm
  · simpa only [orient_norm] using second_norm
  · simpa only [orient_norm] using third_norm
  · simpa only [orient_horizontal] using first_projection
  · simpa only [orient_horizontal] using second_projection
  · simpa only [orient_horizontal] using third_projection
  · exact le_trans (le_abs_self _) (by simpa only [orient_dot] using first_dot)
  · exact le_trans (le_abs_self _) (by simpa only [orient_dot] using second_dot)
  · exact le_trans (le_abs_self _) (by simpa only [orient_dot] using third_dot)

end Erdos132.ThreeMatchingSpokeGap

#print axioms Erdos132.ThreeMatchingSpokeGap.quadrant_determinant_bound
#print axioms Erdos132.ThreeMatchingSpokeGap.upper_half_plane_gap
#print axioms Erdos132.ThreeMatchingSpokeGap.three_directions_gap
