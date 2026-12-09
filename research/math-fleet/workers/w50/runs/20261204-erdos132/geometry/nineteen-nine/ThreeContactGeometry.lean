import FivePointGap
import PlanarGram

namespace Erdos132.ThreeContactGeometry

abbrev Plane := PlanarGram.Plane

noncomputable section

def normSq (A : Plane) : ℝ := (A 0)^2 + (A 1)^2
def dot (A B : Plane) : ℝ := A 0 * B 0 + A 1 * B 1
def det (A B : Plane) : ℝ := A 0 * B 1 - A 1 * B 0
def projection (p q : ℝ) (A : Plane) : ℝ := p*A 0 + q*A 1

/-- The middle ray is a positive linear combination of the two outer rays. -/
def Cone (A B C : Plane) : Prop :=
  ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
    B 0 = α*A 0 + β*C 0 ∧ B 1 = α*A 1 + β*C 1

private theorem cone_swap {A B C : Plane} (h : Cone A B C) : Cone C B A := by
  rcases h with ⟨α, β, ha, hb, hx, hy⟩
  exact ⟨β, α, hb, ha, by linarith, by linarith⟩

private theorem det_swap (A B : Plane) : det B A = -det A B := by
  unfold det
  ring

private theorem squared_distance (A B : Plane) :
    PlanarGram.sqDist A B = normSq A + normSq B - 2*dot A B := by
  rw [PlanarGram.sqDist_coords]
  unfold normSq dot
  ring

private theorem radius_squared {r : ℝ} (radius : 1 < r) : 1 < r^2 := by
  have product := mul_pos (show 0 < r-1 by linarith)
    (show 0 < r+1 by linarith)
  nlinarith only [product]

private theorem unit_det_nonzero {A B : Plane}
    (first_unit : normSq A = 1) (second_unit : normSq B = 1)
    (distinct : 0 < PlanarGram.sqDist A B)
    (short : PlanarGram.sqDist A B < 3) : det A B ≠ 0 := by
  intro zero
  have identity : (dot A B)^2 = 1 := by
    unfold normSq at first_unit second_unit
    unfold det at zero
    unfold dot
    linear_combination ((B 0)^2+(B 1)^2)*first_unit + second_unit -
      (A 0*B 1-A 1*B 0)*zero
  rw [squared_distance, first_unit, second_unit] at distinct short
  have upper : dot A B < 1 := by linarith
  have lower : -1 < dot A B := by linarith
  have positive := mul_pos (sub_pos.mpr upper)
    (show 0 < 1+dot A B by linarith)
  nlinarith only [identity, positive]

private theorem cone_of_determinants {A B C : Plane}
    (outer : 0 < det A C) (first : 0 < det A B)
    (second : 0 < det B C) : Cone A B C := by
  refine ⟨det B C / det A C, det A B / det A C,
    div_pos second outer, div_pos first outer, ?_, ?_⟩
  · have denominator : A 0*C 1-A 1*C 0 ≠ 0 := ne_of_gt outer
    unfold det
    field_simp [denominator]
    <;> ring
  · have denominator : A 0*C 1-A 1*C 0 ≠ 0 := ne_of_gt outer
    unfold det
    field_simp [denominator]
    <;> ring

private theorem first_oriented_middle {A B C : Plane} {p q : ℝ}
    (first_half : 0 < projection p q A)
    (middle_half : 0 < projection p q B)
    (last_half : 0 < projection p q C)
    (first_orientation : 0 < det A B)
    (second_distinct : det B C ≠ 0) (outer_distinct : det A C ≠ 0) :
    Cone A B C ∨ Cone B A C ∨ Cone A C B := by
  rcases lt_trichotomy (det B C) 0 with second | second | second
  · have reverse_second : 0 < det C B := by rw [det_swap]; linarith
    rcases lt_trichotomy (det A C) 0 with outer | outer | outer
    · have reverse_outer : 0 < det C A := by rw [det_swap]; linarith
      have between : Cone C A B :=
        cone_of_determinants reverse_second reverse_outer first_orientation
      exact Or.inr (Or.inl (cone_swap between))
    · exact False.elim (outer_distinct outer)
    · exact Or.inr (Or.inr
        (cone_of_determinants first_orientation outer reverse_second))
  · exact False.elim (second_distinct second)
  · have identity :
        projection p q B * det A C =
          projection p q A * det B C + projection p q C * det A B := by
      unfold projection det
      ring
    have scaled : 0 < projection p q B * det A C := by
      rw [identity]
      exact add_pos (mul_pos first_half second) (mul_pos last_half first_orientation)
    have outer : 0 < det A C := by
      by_contra! contrary
      have nonpositive :=
        mul_nonpos_of_nonneg_of_nonpos middle_half.le contrary
      linarith
    exact Or.inl (cone_of_determinants outer first_orientation second)

/-- Three distinct rays in one open half-plane have a unique possible middle ray. -/
theorem half_plane_middle {A B C : Plane} {p q : ℝ}
    (first_half : 0 < projection p q A)
    (middle_half : 0 < projection p q B)
    (last_half : 0 < projection p q C)
    (first_distinct : det A B ≠ 0)
    (second_distinct : det B C ≠ 0) (outer_distinct : det A C ≠ 0) :
    Cone A B C ∨ Cone B A C ∨ Cone A C B := by
  rcases lt_trichotomy (det A B) 0 with first | first | first
  · have reverse_first : 0 < det B A := by rw [det_swap]; linarith
    rcases first_oriented_middle middle_half first_half last_half
      reverse_first outer_distinct second_distinct with middle | middle | middle
    · exact Or.inr (Or.inl middle)
    · exact Or.inl middle
    · exact Or.inr (Or.inr (cone_swap middle))
  · exact False.elim (first_distinct first)
  · exact first_oriented_middle first_half middle_half last_half
      first second_distinct outer_distinct

/-- Three distinct unit-circle points whose pairwise squared distances are below
three lie in an open half-plane, and one is in the positive cone of the other two. -/
theorem unit_three_middle {A B C : Plane}
    (first_unit : normSq A = 1) (middle_unit : normSq B = 1)
    (last_unit : normSq C = 1)
    (first_distinct : 0 < PlanarGram.sqDist A B)
    (outer_distinct : 0 < PlanarGram.sqDist A C)
    (last_distinct : 0 < PlanarGram.sqDist B C)
    (first_short : PlanarGram.sqDist A B < 3)
    (outer_short : PlanarGram.sqDist A C < 3)
    (last_short : PlanarGram.sqDist B C < 3) :
    Cone A B C ∨ Cone B A C ∨ Cone A C B := by
  have half := FivePointGap.three_contact_half_plane first_unit middle_unit last_unit
    (by simpa [PlanarGram.sqDist_coords] using first_short)
    (by simpa [PlanarGram.sqDist_coords] using outer_short)
    (by simpa [PlanarGram.sqDist_coords] using last_short)
  apply half_plane_middle
    (p := A 0+B 0+C 0) (q := A 1+B 1+C 1)
  · simpa [projection, mul_comm] using half.1
  · simpa [projection, mul_comm] using half.2.1
  · simpa [projection, mul_comm] using half.2.2
  · exact unit_det_nonzero first_unit middle_unit first_distinct first_short
  · exact unit_det_nonzero middle_unit last_unit last_distinct last_short
  · exact unit_det_nonzero first_unit last_unit outer_distinct outer_short

/-- Both chords adjacent to the middle point are strictly shorter than the
outer chord. This follows from dot products without choosing an angle. -/
theorem middle_chords_shorter {A B C : Plane}
    (first_unit : normSq A = 1) (middle_unit : normSq B = 1)
    (last_unit : normSq C = 1)
    (outer_distinct : 0 < PlanarGram.sqDist A C)
    (outer_short : PlanarGram.sqDist A C < 3)
    (middle : Cone A B C) :
    PlanarGram.sqDist A B < PlanarGram.sqDist A C ∧
      PlanarGram.sqDist B C < PlanarGram.sqDist A C := by
  rcases middle with ⟨α, β, ha, hb, hx, hy⟩
  have middle_circle : (α*A 0+β*C 0)^2+(α*A 1+β*C 1)^2 = 1 := by
    rw [← hx, ← hy]
    exact middle_unit
  have mass := FivePointGap.cone_weights_gt_one ha hb first_unit last_unit
    middle_circle (by simpa [PlanarGram.sqDist_coords] using outer_distinct)
  have first_dot : dot A B ≤ 1 := by
    have nonnegative : 0 ≤ PlanarGram.sqDist A B := by
      unfold PlanarGram.sqDist
      positivity
    rw [squared_distance, first_unit, middle_unit] at nonnegative
    linarith
  have last_dot : dot B C ≤ 1 := by
    have nonnegative : 0 ≤ PlanarGram.sqDist B C := by
      unfold PlanarGram.sqDist
      positivity
    rw [squared_distance, middle_unit, last_unit] at nonnegative
    linarith
  have outer_dot : 0 < 1+dot A C := by
    rw [squared_distance, first_unit, last_unit] at outer_short
    linarith
  have identity : dot A B + dot B C = (α+β)*(1+dot A C) := by
    unfold dot
    rw [hx, hy]
    unfold normSq at first_unit last_unit
    linear_combination α*first_unit + β*last_unit
  have strict_sum : 1+dot A C < dot A B + dot B C := by
    have positive := mul_pos (sub_pos.mpr mass) outer_dot
    nlinarith only [identity, positive]
  constructor
  · rw [squared_distance, squared_distance, first_unit, middle_unit, last_unit]
    linarith
  · rw [squared_distance, squared_distance, first_unit, middle_unit, last_unit]
    linarith

/-- The short-side five-point obstruction in arbitrary Cartesian coordinates,
with the unit observer at the origin. -/
theorem short_side_unit_impossible {r a b c d e f x y : ℝ}
    (radius : 1 < r) (radius_bound : r^2 ≤ 3)
    (first_unit : a^2+b^2 = 1)
    (second_unit : c^2+d^2 = 1)
    (third_unit : e^2+f^2 = 1)
    (distinct : 0 < (a-c)^2+(b-d)^2)
    (chord_short : (a-c)^2+(b-d)^2 ≤ 1)
    (outer_bound : (a-e)^2+(b-f)^2 ≤ r^2)
    (other_short : (c-e)^2+(d-f)^2 ≤ 1)
    (center_bound : x^2+y^2 ≤ 1)
    (first_diameter : (x-a)^2+(y-b)^2 = r^2)
    (second_diameter : (x-c)^2+(y-d)^2 = r^2)
    (third_short : (x-e)^2+(y-f)^2 ≤ 1) : False := by
  have perpendicular : x*(a-c)+y*(b-d) = 0 := by
    nlinarith only [first_unit, second_unit, first_diameter, second_diameter]
  have radial_perpendicular : (a+c)*(a-c)+(b+d)*(b-d) = 0 := by
    nlinarith only [first_unit, second_unit]
  have parallel : x*(b+d)-y*(a+c) = 0 := by
    by_contra contrary
    have first : (x*(b+d)-y*(a+c))*(a-c) = 0 := by
      linear_combination (b+d)*perpendicular-y*radial_perpendicular
    have second : (x*(b+d)-y*(a+c))*(b-d) = 0 := by
      linear_combination x*radial_perpendicular-(a+c)*perpendicular
    have first_zero := sub_eq_zero.mp ((mul_eq_zero.mp first).resolve_left contrary)
    have second_zero := sub_eq_zero.mp ((mul_eq_zero.mp second).resolve_left contrary)
    rw [first_zero, second_zero] at distinct
    norm_num at distinct
  let n := x^2+y^2
  let m := (a+c)^2+(b+d)^2
  let z := x*(a+c)+y*(b+d)
  let vc := x*e+y*f
  let tc := (a+c)*e+(b+d)*f
  have n_nonnegative : 0 ≤ n := by dsimp [n]; positivity
  have n_bound : n ≤ 1 := center_bound
  have m_bound : 3 ≤ m := by
    dsimp [m]
    nlinarith only [first_unit, second_unit, chord_short]
  have radius_square : 1 < r^2 := radius_squared radius
  have z_value : z = n+1-r^2 := by
    dsimp [z, n]
    nlinarith only [first_unit, second_unit, first_diameter, second_diameter]
  have gram : z^2 = n*m := by
    dsimp [z, n, m]
    linear_combination -(x*(b+d)-y*(a+c))*parallel
  have z_less : z < n := by linarith only [z_value, radius_square]
  have z_negative : z < 0 := by
    by_contra! contrary
    have square_bound : z^2 ≤ n^2 := by
      have product := mul_nonneg (show 0 ≤ n-z by linarith)
        (show 0 ≤ n+z by linarith)
      nlinarith only [product]
    have norm_square : n^2 ≤ n := by
      have product := mul_nonneg n_nonnegative (sub_nonneg.mpr n_bound)
      nlinarith only [product]
    have lower : 3*n ≤ n*m := by
      have product := mul_nonneg n_nonnegative (show 0 ≤ m-3 by linarith)
      nlinarith only [product]
    nlinarith only [gram, square_bound, norm_square, lower, z_less, contrary]
  have n_positive : 0 < n := by
    by_contra! contrary
    have zero : n = 0 := le_antisymm contrary n_nonnegative
    rw [zero, zero_mul] at gram
    have positive_square := mul_pos_of_neg_of_neg z_negative z_negative
    nlinarith only [gram, positive_square]
  have vc_positive : 0 < vc := by
    have bound : n ≤ 2*vc := by
      dsimp [n, vc]
      nlinarith only [third_unit, third_short]
    linarith
  have tc_nonnegative : 0 ≤ tc := by
    dsimp [tc]
    nlinarith only [first_unit, second_unit, third_unit,
      outer_bound, other_short, radius_bound]
  have identity : z*tc = m*vc := by
    dsimp [z, tc, m, vc]
    linear_combination ((a+c)*f-(b+d)*e)*parallel
  have positive := mul_pos (show 0 < m by linarith) vc_positive
  have nonpositive := mul_nonpos_of_nonpos_of_nonneg z_negative.le tc_nonnegative
  linarith only [identity, positive, nonpositive]

private theorem palette_bound {s r : ℝ} (radius : 1 < r)
    (palette : s ≤ 1 ∨ s = r^2) : s ≤ r^2 := by
  rcases palette with short | diameter
  · exact le_trans short (radius_squared radius).le
  · exact diameter.le

private theorem distance_comm (A B : Plane) :
    PlanarGram.sqDist A B = PlanarGram.sqDist B A := by
  simp only [PlanarGram.sqDist, dist_comm]

private theorem unit_three_diameters_impossible {A B C V : Plane} {r : ℝ}
    (radius : 1 < r)
    (first_unit : normSq A = 1) (middle_unit : normSq B = 1)
    (last_unit : normSq C = 1)
    (outer_distinct : 0 < PlanarGram.sqDist A C)
    (outer_short : PlanarGram.sqDist A C < 3)
    (middle : Cone A B C)
    (first_diameter : PlanarGram.sqDist V A = r^2)
    (middle_diameter : PlanarGram.sqDist V B = r^2)
    (last_diameter : PlanarGram.sqDist V C = r^2) : False := by
  rcases middle with ⟨α, β, ha, hb, hx, hy⟩
  have middle_circle : (α*A 0+β*C 0)^2+(α*A 1+β*C 1)^2 = 1 := by
    rw [← hx, ← hy]
    exact middle_unit
  have mass := FivePointGap.cone_weights_gt_one ha hb first_unit last_unit
    middle_circle (by simpa [PlanarGram.sqDist_coords] using outer_distinct)
  have first_projection : dot V A = dot V B := by
    rw [squared_distance, first_unit] at first_diameter
    rw [squared_distance, middle_unit] at middle_diameter
    linarith
  have last_projection : dot V A = dot V C := by
    rw [squared_distance, first_unit] at first_diameter
    rw [squared_distance, last_unit] at last_diameter
    linarith
  have weighted : dot V B = α*dot V A+β*dot V C := by
    unfold dot
    rw [hx, hy]
    ring
  rw [← first_projection, ← last_projection] at weighted
  have factor : (α+β-1)*dot V A = 0 := by
    nlinarith only [weighted]
  have first_zero : dot V A = 0 :=
    (mul_eq_zero.mp factor).resolve_left (by linarith only [mass])
  have last_zero : dot V C = 0 := by rw [← last_projection]; exact first_zero
  have outer_nonzero := unit_det_nonzero first_unit last_unit outer_distinct outer_short
  have x_product : det A C * V 0 = 0 := by
    unfold det
    unfold dot at first_zero last_zero
    linear_combination C 1*first_zero-A 1*last_zero
  have y_product : det A C * V 1 = 0 := by
    unfold det
    unfold dot at first_zero last_zero
    linear_combination A 0*last_zero-C 0*first_zero
  have x_zero := (mul_eq_zero.mp x_product).resolve_left outer_nonzero
  have y_zero := (mul_eq_zero.mp y_product).resolve_left outer_nonzero
  rw [PlanarGram.sqDist_coords, x_zero, y_zero] at first_diameter
  unfold normSq at first_unit
  nlinarith only [first_diameter, first_unit, radius_squared radius]

/-- If three unit contacts have a middle ray, that middle point cannot have a
diameter mate within the unit disk when the diameter is below sqrt three. -/
theorem middle_has_no_diameter_mate {A B C V : Plane} {r : ℝ}
    (radius : 1 < r) (radius_bound : r^2 < 3)
    (first_unit : normSq A = 1) (middle_unit : normSq B = 1)
    (last_unit : normSq C = 1)
    (first_distinct : 0 < PlanarGram.sqDist A B)
    (outer_distinct : 0 < PlanarGram.sqDist A C)
    (last_distinct : 0 < PlanarGram.sqDist B C)
    (first_palette : PlanarGram.sqDist A B ≤ 1 ∨ PlanarGram.sqDist A B = r^2)
    (outer_palette : PlanarGram.sqDist A C ≤ 1 ∨ PlanarGram.sqDist A C = r^2)
    (last_palette : PlanarGram.sqDist B C ≤ 1 ∨ PlanarGram.sqDist B C = r^2)
    (middle : Cone A B C)
    (center_bound : normSq V ≤ 1)
    (middle_diameter : PlanarGram.sqDist V B = r^2)
    (first_mate_palette : PlanarGram.sqDist V A ≤ 1 ∨ PlanarGram.sqDist V A = r^2)
    (last_mate_palette : PlanarGram.sqDist V C ≤ 1 ∨ PlanarGram.sqDist V C = r^2) :
    False := by
  have outer_bound := palette_bound radius outer_palette
  have outer_short : PlanarGram.sqDist A C < 3 :=
    lt_of_le_of_lt outer_bound radius_bound
  have chords := middle_chords_shorter first_unit middle_unit last_unit
    outer_distinct outer_short middle
  have first_short : PlanarGram.sqDist A B ≤ 1 := by
    rcases first_palette with short | diameter
    · exact short
    · linarith only [chords.1, outer_bound, diameter]
  have last_short : PlanarGram.sqDist B C ≤ 1 := by
    rcases last_palette with short | diameter
    · exact short
    · linarith only [chords.2, outer_bound, diameter]
  rcases first_mate_palette with first | first
  · rcases last_mate_palette with last | last
    · rcases middle with ⟨α, β, ha, hb, hx, hy⟩
      have middle_circle : (α*A 0+β*C 0)^2+(α*A 1+β*C 1)^2 = 1 := by
        rw [← hx, ← hy]
        exact middle_unit
      have mass := FivePointGap.cone_weights_gt_one ha hb first_unit last_unit
        middle_circle (by simpa [PlanarGram.sqDist_coords] using outer_distinct)
      have bound := FivePointGap.cone_contact_short ha.le hb.le mass.le
        first_unit last_unit middle_circle
        (by simpa [PlanarGram.sqDist_coords] using first)
        (by simpa [PlanarGram.sqDist_coords] using last)
      rw [← hx, ← hy] at bound
      rw [PlanarGram.sqDist_coords] at middle_diameter
      nlinarith only [bound, middle_diameter, radius_squared radius]
    · apply short_side_unit_impossible radius radius_bound.le
        last_unit middle_unit first_unit
        (by simpa only [PlanarGram.sqDist_coords] using
          (show 0 < PlanarGram.sqDist C B by rw [distance_comm]; exact last_distinct))
        (by simpa only [PlanarGram.sqDist_coords] using
          (show PlanarGram.sqDist C B ≤ 1 by rw [distance_comm]; exact last_short))
        (by simpa only [PlanarGram.sqDist_coords] using
          (show PlanarGram.sqDist C A ≤ r^2 by rw [distance_comm]; exact outer_bound))
        (by simpa only [PlanarGram.sqDist_coords] using
          (show PlanarGram.sqDist B A ≤ 1 by rw [distance_comm]; exact first_short))
        center_bound
        (by simpa only [PlanarGram.sqDist_coords] using last)
        (by simpa only [PlanarGram.sqDist_coords] using middle_diameter)
        (by simpa only [PlanarGram.sqDist_coords] using first)
  · rcases last_mate_palette with last | last
    · exact short_side_unit_impossible radius radius_bound.le
        first_unit middle_unit last_unit
        (by simpa only [PlanarGram.sqDist_coords] using first_distinct)
        (by simpa only [PlanarGram.sqDist_coords] using first_short)
        (by simpa only [PlanarGram.sqDist_coords] using outer_bound)
        (by simpa only [PlanarGram.sqDist_coords] using last_short)
        center_bound
        (by simpa only [PlanarGram.sqDist_coords] using first)
        (by simpa only [PlanarGram.sqDist_coords] using middle_diameter)
        (by simpa only [PlanarGram.sqDist_coords] using last)
    · exact unit_three_diameters_impossible radius first_unit middle_unit last_unit
        outer_distinct outer_short middle first middle_diameter last

/-- A possible diameter mate of one contact, with all three contact distances
in the same short-or-diameter palette. -/
def HasDiameterMate (r : ℝ) (A B C P : Plane) : Prop :=
  ∃ V : Plane, normSq V ≤ 1 ∧ PlanarGram.sqDist V P = r^2 ∧
    (PlanarGram.sqDist V A ≤ 1 ∨ PlanarGram.sqDist V A = r^2) ∧
    (PlanarGram.sqDist V B ≤ 1 ∨ PlanarGram.sqDist V B = r^2) ∧
    (PlanarGram.sqDist V C ≤ 1 ∨ PlanarGram.sqDist V C = r^2)

/-- Three distinct unit contacts cannot all be diameter endpoints when the
observer has no diameter spoke and the diameter is strictly below sqrt three. -/
theorem three_contacts_impossible {A B C : Plane} {r : ℝ}
    (radius : 1 < r) (radius_bound : r^2 < 3)
    (first_unit : normSq A = 1) (middle_unit : normSq B = 1)
    (last_unit : normSq C = 1)
    (first_distinct : 0 < PlanarGram.sqDist A B)
    (outer_distinct : 0 < PlanarGram.sqDist A C)
    (last_distinct : 0 < PlanarGram.sqDist B C)
    (first_palette : PlanarGram.sqDist A B ≤ 1 ∨ PlanarGram.sqDist A B = r^2)
    (outer_palette : PlanarGram.sqDist A C ≤ 1 ∨ PlanarGram.sqDist A C = r^2)
    (last_palette : PlanarGram.sqDist B C ≤ 1 ∨ PlanarGram.sqDist B C = r^2)
    (first_mate : HasDiameterMate r A B C A)
    (middle_mate : HasDiameterMate r A B C B)
    (last_mate : HasDiameterMate r A B C C) : False := by
  have first_bound := palette_bound radius first_palette
  have outer_bound := palette_bound radius outer_palette
  have last_bound := palette_bound radius last_palette
  rcases unit_three_middle first_unit middle_unit last_unit
    first_distinct outer_distinct last_distinct
    (lt_of_le_of_lt first_bound radius_bound)
    (lt_of_le_of_lt outer_bound radius_bound)
    (lt_of_le_of_lt last_bound radius_bound) with middle | middle | middle
  · rcases middle_mate with ⟨V, center, diameter, first, _, last⟩
    exact middle_has_no_diameter_mate radius radius_bound first_unit middle_unit last_unit
      first_distinct outer_distinct last_distinct
      first_palette outer_palette last_palette middle center diameter first last
  · rcases first_mate with ⟨V, center, diameter, _, second, last⟩
    apply middle_has_no_diameter_mate radius radius_bound middle_unit first_unit last_unit
      (by rw [distance_comm]; exact first_distinct) last_distinct outer_distinct
      (by simpa only [distance_comm B A] using first_palette)
      last_palette outer_palette middle center diameter second last
  · rcases last_mate with ⟨V, center, diameter, first, second, _⟩
    apply middle_has_no_diameter_mate radius radius_bound first_unit last_unit middle_unit
      outer_distinct first_distinct
      (by rw [distance_comm]; exact last_distinct)
      outer_palette first_palette
      (by simpa only [distance_comm C B] using last_palette)
      middle center diameter first second

private def normalize (u : Plane) (L : ℝ) (A : Plane) : Plane :=
  L⁻¹ • (A-u)

private theorem normalize_distance (u A B : Plane) {L : ℝ} (length : 0 < L) :
    PlanarGram.sqDist (normalize u L A) (normalize u L B) =
      PlanarGram.sqDist A B / L^2 := by
  simp only [PlanarGram.sqDist_coords, normalize, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  field_simp [ne_of_gt length]
  <;> ring

private theorem normalize_norm (u A : Plane) {L : ℝ} (length : 0 < L) :
    normSq (normalize u L A) = PlanarGram.sqDist u A / L^2 := by
  simp only [normSq, PlanarGram.sqDist_coords, normalize, PiLp.smul_apply,
    PiLp.sub_apply, smul_eq_mul]
  field_simp [ne_of_gt length]
  <;> ring

/-- The penultimate contacts of an observer that are also diameter endpoints. -/
noncomputable def diameterContacts (S : Finset Plane) (u : Plane) (L D : ℝ) :
    Finset Plane := by
  classical
  exact S.filter fun A =>
    PlanarGram.sqDist u A = L^2 ∧ ∃ V ∈ S, PlanarGram.sqDist A V = D^2

/-- Translation and scaling transport the normalized obstruction to any finite
planar set with the stated two-largest-distance palette. -/
theorem three_set_contacts_impossible {S : Finset Plane} {u A B C : Plane} {L D : ℝ}
    (observer : u ∈ S)
    (length : 0 < L) (diameter : L < D) (diameter_bound : D^2 < 3*L^2)
    (palette : ∀ P ∈ S, ∀ Q ∈ S,
      PlanarGram.sqDist P Q ≤ L^2 ∨ PlanarGram.sqDist P Q = D^2)
    (nonendpoint : ∀ V ∈ S, PlanarGram.sqDist u V ≠ D^2)
    (first : A ∈ diameterContacts S u L D)
    (second : B ∈ diameterContacts S u L D)
    (third : C ∈ diameterContacts S u L D)
    (first_distinct : A ≠ B) (outer_distinct : A ≠ C)
    (last_distinct : B ≠ C) : False := by
  classical
  simp only [diameterContacts, Finset.mem_filter] at first second third
  rcases first with ⟨first_member, first_length, first_mate⟩
  rcases second with ⟨second_member, second_length, second_mate⟩
  rcases third with ⟨third_member, third_length, third_mate⟩
  have length_square : 0 < L^2 := pow_pos length 2
  have ratio : 1 < D/L := (lt_div_iff₀ length).mpr (by simpa using diameter)
  have ratio_bound : (D/L)^2 < 3 := by
    rw [div_pow]
    exact (div_lt_iff₀ length_square).mpr diameter_bound
  have normalized_palette (P Q : Plane) (p_member : P ∈ S) (q_member : Q ∈ S) :
      PlanarGram.sqDist (normalize u L P) (normalize u L Q) ≤ 1 ∨
        PlanarGram.sqDist (normalize u L P) (normalize u L Q) = (D/L)^2 := by
    rw [normalize_distance u P Q length]
    rcases palette P p_member Q q_member with short | long
    · left
      exact (div_le_iff₀ length_square).mpr (by simpa using short)
    · right
      rw [long, div_pow]
  have normalized_mate (P : Plane)
      (mate : ∃ V ∈ S, PlanarGram.sqDist P V = D^2) :
      HasDiameterMate (D/L) (normalize u L A) (normalize u L B)
        (normalize u L C) (normalize u L P) := by
    rcases mate with ⟨V, v_member, contact⟩
    have short : PlanarGram.sqDist u V ≤ L^2 :=
      (palette u observer V v_member).resolve_right (nonendpoint V v_member)
    refine ⟨normalize u L V, ?_, ?_,
      normalized_palette V A v_member first_member,
      normalized_palette V B v_member second_member,
      normalized_palette V C v_member third_member⟩
    · rw [normalize_norm u V length]
      exact (div_le_iff₀ length_square).mpr (by simpa using short)
    · rw [normalize_distance u V P length, distance_comm V P, contact, div_pow]
  apply three_contacts_impossible
    (A := normalize u L A) (B := normalize u L B) (C := normalize u L C)
    ratio ratio_bound
  · rw [normalize_norm u A length, first_length, div_self (ne_of_gt length_square)]
  · rw [normalize_norm u B length, second_length, div_self (ne_of_gt length_square)]
  · rw [normalize_norm u C length, third_length, div_self (ne_of_gt length_square)]
  · rw [normalize_distance u A B length]
    exact div_pos (PlanarGram.sqDist_pos first_distinct) length_square
  · rw [normalize_distance u A C length]
    exact div_pos (PlanarGram.sqDist_pos outer_distinct) length_square
  · rw [normalize_distance u B C length]
    exact div_pos (PlanarGram.sqDist_pos last_distinct) length_square
  · exact normalized_palette A B first_member second_member
  · exact normalized_palette A C first_member third_member
  · exact normalized_palette B C second_member third_member
  · exact normalized_mate A first_mate
  · exact normalized_mate B second_mate
  · exact normalized_mate C third_mate

/-- Every non-diameter endpoint has at most two penultimate-distance neighbors
among the diameter endpoints whenever D² < 3L². -/
theorem diameter_contacts_card_le_two {S : Finset Plane} {u : Plane} {L D : ℝ}
    (observer : u ∈ S)
    (length : 0 < L) (diameter : L < D) (diameter_bound : D^2 < 3*L^2)
    (palette : ∀ P ∈ S, ∀ Q ∈ S,
      PlanarGram.sqDist P Q ≤ L^2 ∨ PlanarGram.sqDist P Q = D^2)
    (nonendpoint : ∀ V ∈ S, PlanarGram.sqDist u V ≠ D^2) :
    (diameterContacts S u L D).card ≤ 2 := by
  classical
  let T := diameterContacts S u L D
  change T.card ≤ 2
  by_cases first_exists : ∃ A, A ∈ T
  · rcases first_exists with ⟨A, first⟩
    by_cases second_exists : ∃ B, B ∈ T ∧ B ≠ A
    · rcases second_exists with ⟨B, second, distinct⟩
      have subset : T ⊆ {A, B} := by
        intro C third
        by_cases equal_first : C = A
        · simp [equal_first]
        by_cases equal_second : C = B
        · simp [equal_second]
        exact False.elim (three_set_contacts_impossible observer length diameter
          diameter_bound palette nonendpoint first second third
          (Ne.symm distinct) (Ne.symm equal_first) (Ne.symm equal_second))
      have bound := Finset.card_le_card subset
      simpa [Ne.symm distinct] using bound
    · have subset : T ⊆ {A} := by
        intro B second
        have equal : B = A := by
          by_contra distinct
          exact second_exists ⟨B, second, distinct⟩
        simp [equal]
      have bound : T.card ≤ 1 := by simpa using Finset.card_le_card subset
      omega
  · have subset : T ⊆ ∅ := by
      intro A first
      exact False.elim (first_exists ⟨A, first⟩)
    have bound : T.card ≤ 0 := by simpa using Finset.card_le_card subset
    omega

end

end Erdos132.ThreeContactGeometry

#print axioms Erdos132.ThreeContactGeometry.half_plane_middle
#print axioms Erdos132.ThreeContactGeometry.unit_three_middle
#print axioms Erdos132.ThreeContactGeometry.middle_chords_shorter
#print axioms Erdos132.ThreeContactGeometry.short_side_unit_impossible

#print axioms Erdos132.ThreeContactGeometry.middle_has_no_diameter_mate
#print axioms Erdos132.ThreeContactGeometry.three_contacts_impossible

#print axioms Erdos132.ThreeContactGeometry.three_set_contacts_impossible
#print axioms Erdos132.ThreeContactGeometry.diameter_contacts_card_le_two
