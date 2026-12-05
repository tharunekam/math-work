import Init.Data.Rat.Lemmas

namespace W122.TorsionOrbit

/-- A positive integral input with positive integral slopes lies more than the
entire branch-root span beyond the largest root.  Only lower bounds by one
for the minimum-root slope and the input are needed. -/
theorem input_beyond_span {lo hi o h k x v : Rat} (roots : lo < hi)
    (origin : hi < o) (slope : 1 ≤ k) (input : 1 ≤ x)
    (scale : h = k * (o - lo)) (point : v = o + h * x) :
    hi - lo < v - hi := by
  have a := Rat.mul_le_mul_of_nonneg_right slope (show 0 ≤ o-lo by grind)
  have hpos : 0 ≤ h := by grind
  have b := Rat.mul_le_mul_of_nonneg_left input hpos
  grind

/-- Two marks beyond the branch span cannot obey the abscissa relation for
translation by any of the three nontrivial rational points of order two. -/
theorem distinct_torsion_orbits {lo hi e f g v w : Rat} (roots : lo < hi)
    (e1 : lo ≤ e) (e2 : e ≤ hi) (f1 : lo ≤ f) (f2 : f ≤ hi)
    (g1 : lo ≤ g) (g2 : g ≤ hi)
    (vp : hi-lo < v-hi) (wp : hi-lo < w-hi) :
    (v-e)*(w-e) ≠ (e-f)*(e-g) := by
  let D := hi-lo
  have d : 0 < D := by dsimp [D]; grind
  have vgt : D < v-e := by dsimp [D]; grind
  have wgt : D < w-e := by dsimp [D]; grind
  have x1 := Rat.mul_lt_mul_of_pos_right vgt d
  have x2 := Rat.mul_lt_mul_of_pos_left wgt (show 0 < v-e by grind)
  have a := Rat.mul_nonneg (show 0 ≤ D-(e-f) by dsimp [D]; grind)
                            (show 0 ≤ D+(e-g) by dsimp [D]; grind)
  have b := Rat.mul_nonneg (show 0 ≤ D+(e-f) by dsimp [D]; grind)
                            (show 0 ≤ D-(e-g) by dsimp [D]; grind)
  grind

/-- Under c=(t+1)b+1, the marks 0 and t satisfy the abscissa relation
for translation by the point of order two with coordinate -b. -/
theorem zero_and_parameter {t b c : Rat} (rel : c=(t+1)*b+1) :
    (b*c*t-(-b))*(0-(-b))=((-b)-(-c))*((-b)-(-b*c)) := by grind

theorem sadowski_parameter (t : Rat) :
    (12*t^2+19*t+8)=(t+1)*(12*t+7)+1 := by grind

theorem reflected_unit (t : Rat) :
    (96*t^3 + 176*t^2 + 102*t + 17)^2 -
      (12*t^2+19*t+8)*(12*t^2+7*t+1)*(8*t+6)^2 = 1 := by grind

#print axioms input_beyond_span
#print axioms distinct_torsion_orbits
#print axioms zero_and_parameter
#print axioms sadowski_parameter
#print axioms reflected_unit
end W122.TorsionOrbit
