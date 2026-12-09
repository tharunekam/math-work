import ThreeMatchingSpokeGap
import PlanarGram

namespace Erdos132.ThreeMatchingGeometry

open Erdos132.PlanarGram

noncomputable section

def segmentDot (A B C E : Plane) : ℝ :=
  (A 0-B 0)*(C 0-E 0)+(A 1-B 1)*(C 1-E 1)

def segmentCross (A B C E : Plane) : ℝ :=
  (A 0-B 0)*(C 1-E 1)-(A 1-B 1)*(C 0-E 0)

def CrossBound (A B C E : Plane) (s : ℝ) : Prop :=
  sqDist A C ≤ s ∧ sqDist A E ≤ s ∧ sqDist B C ≤ s ∧ sqDist B E ≤ s

/-- Four bounded cross distances bound the scalar product of the segment vectors. -/
theorem four_cross_dot_bound {A B C E : Plane} {s d e : ℝ}
    (first_length : sqDist A B = d) (second_length : sqDist C E = e)
    (cross : CrossBound A B C E s) :
    |segmentDot A B C E| ≤ 2*s-(d+e)/2 := by
  have first_identity :
      2*(sqDist A C+sqDist B E) =
        sqDist A B+sqDist C E-2*segmentDot A B C E+
          (A 0+B 0-C 0-E 0)^2+(A 1+B 1-C 1-E 1)^2 := by
    simp only [sqDist_coords, segmentDot]
    ring
  have second_identity :
      2*(sqDist A E+sqDist B C) =
        sqDist A B+sqDist C E+2*segmentDot A B C E+
          (A 0+B 0-C 0-E 0)^2+(A 1+B 1-C 1-E 1)^2 := by
    simp only [sqDist_coords, segmentDot]
    ring
  rw [first_length, second_length] at first_identity second_identity
  have horizontal := sq_nonneg (A 0+B 0-C 0-E 0)
  have vertical := sq_nonneg (A 1+B 1-C 1-E 1)
  rcases cross with ⟨ac, ae, bc, be⟩
  apply abs_le.mpr
  constructor
  · nlinarith only [first_identity, horizontal, vertical, ac, be]
  · nlinarith only [second_identity, horizontal, vertical, ae, bc]

/-- Coordinates in the outsider-edge frame, divided by its squared length. -/
def direction (u v : Plane) (s : ℝ) (A B : Plane) : ThreeMatchingSpokeGap.Vector :=
  (segmentDot A B u v / s, segmentCross u v A B / s)

/-- The normalized direction has squared norm equal to the squared-length ratio. -/
theorem direction_norm {u v A B : Plane} {s d : ℝ}
    (scale_positive : 0 < s)
    (axis_length : sqDist u v = s) (segment_length : sqDist A B = d) :
    (direction u v s A B).1^2+(direction u v s A B).2^2 = d/s := by
  have identity :
      (segmentDot A B u v)^2+(segmentCross u v A B)^2 =
        sqDist A B*sqDist u v := by
    simp only [sqDist_coords, segmentDot, segmentCross]
    ring
  calc
    _ = ((segmentDot A B u v)^2+(segmentCross u v A B)^2)/s^2 := by
      dsimp [direction]
      field_simp [ne_of_gt scale_positive]
      <;> ring
    _ = (sqDist A B*sqDist u v)/s^2 := by rw [identity]
    _ = d/s := by
      rw [segment_length, axis_length]
      field_simp [ne_of_gt scale_positive]
      <;> ring

/-- The normalized frame preserves scalar products after division by its scale. -/
theorem directions_dot {u v A B C E : Plane} {s : ℝ}
    (scale_positive : 0 < s) (axis_length : sqDist u v = s) :
    (direction u v s A B).1*(direction u v s C E).1+
      (direction u v s A B).2*(direction u v s C E).2 =
        segmentDot A B C E/s := by
  have identity :
      segmentDot A B u v*segmentDot C E u v+
        segmentCross u v A B*segmentCross u v C E =
          sqDist u v*segmentDot A B C E := by
    simp only [sqDist_coords, segmentDot, segmentCross]
    ring
  calc
    _ = (segmentDot A B u v*segmentDot C E u v+
        segmentCross u v A B*segmentCross u v C E)/s^2 := by
      dsimp [direction]
      field_simp [ne_of_gt scale_positive]
      <;> ring
    _ = (sqDist u v*segmentDot A B C E)/s^2 := by rw [identity]
    _ = segmentDot A B C E/s := by
      rw [axis_length]
      field_simp [ne_of_gt scale_positive]
      <;> ring

private theorem horizontal_bound {u v A B : Plane} {s d : ℝ}
    (scale_positive : 0 < s)
    (axis_length : sqDist u v = s) (segment_length : sqDist A B = d)
    (cross : CrossBound A B u v s) :
    |(direction u v s A B).1| ≤ (3-d/s)/2 := by
  have bound := four_cross_dot_bound segment_length axis_length cross
  change |segmentDot A B u v/s| ≤ (3-d/s)/2
  rw [abs_div, abs_of_pos scale_positive]
  apply (div_le_iff₀ scale_positive).mpr
  have identity : ((3-d/s)/2)*s = 2*s-(d+s)/2 := by
    field_simp [ne_of_gt scale_positive]
    <;> ring
  rw [identity]
  exact bound

private theorem pair_bound {u v A B C E : Plane} {s d : ℝ}
    (scale_positive : 0 < s) (axis_length : sqDist u v = s)
    (first_length : sqDist A B = d) (second_length : sqDist C E = d)
    (cross : CrossBound A B C E s) :
    |(direction u v s A B).1*(direction u v s C E).1+
      (direction u v s A B).2*(direction u v s C E).2| ≤ 2-d/s := by
  rw [directions_dot scale_positive axis_length, abs_div, abs_of_pos scale_positive]
  apply (div_le_iff₀ scale_positive).mpr
  have identity : (2-d/s)*s = 2*s-(d+d)/2 := by
    field_simp [ne_of_gt scale_positive]
    <;> ring
  rw [identity]
  exact four_cross_dot_bound first_length second_length cross

/-- Three equally long induced segments and a shorter edge whose four spokes
to each segment are bounded force the strict five-quarters squared-length gap. -/
theorem three_segments_edge_gap {u v A B C E F G : Plane} {s d : ℝ}
    (scale_positive : 0 < s) (axis_length : sqDist u v = s)
    (first_length : sqDist A B = d)
    (second_length : sqDist C E = d)
    (third_length : sqDist F G = d)
    (first_cross : CrossBound A B C E s)
    (second_cross : CrossBound A B F G s)
    (third_cross : CrossBound C E F G s)
    (first_spokes : CrossBound A B u v s)
    (second_spokes : CrossBound C E u v s)
    (third_spokes : CrossBound F G u v s) : 4*d < 5*s := by
  have gap := ThreeMatchingSpokeGap.three_directions_gap
    (direction u v s A B) (direction u v s C E) (direction u v s F G)
    (direction_norm scale_positive axis_length first_length)
    (direction_norm scale_positive axis_length second_length)
    (direction_norm scale_positive axis_length third_length)
    (horizontal_bound scale_positive axis_length first_length first_spokes)
    (horizontal_bound scale_positive axis_length second_length second_spokes)
    (horizontal_bound scale_positive axis_length third_length third_spokes)
    (pair_bound scale_positive axis_length first_length second_length first_cross)
    (pair_bound scale_positive axis_length first_length third_length second_cross)
    (pair_bound scale_positive axis_length second_length third_length third_cross)
  have scaled := (div_lt_iff₀ scale_positive).mp gap
  nlinarith only [scaled]

end

end Erdos132.ThreeMatchingGeometry

#print axioms Erdos132.ThreeMatchingGeometry.four_cross_dot_bound
#print axioms Erdos132.ThreeMatchingGeometry.direction_norm
#print axioms Erdos132.ThreeMatchingGeometry.directions_dot
#print axioms Erdos132.ThreeMatchingGeometry.three_segments_edge_gap
