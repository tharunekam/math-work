import PlanarGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.CollinearCoordinates

open PlanarGram

noncomputable def along (a b p : Plane) : ℝ :=
  ((p 0-a 0)*(b 0-a 0)+(p 1-a 1)*(b 1-a 1))/sqDist a b

noncomputable def across (a b p : Plane) : ℝ :=
  ((b 0-a 0)*(p 1-a 1)-(b 1-a 1)*(p 0-a 0))/sqDist a b

theorem normalized_distance {a b : Plane} (ab : a≠b) (p q : Plane) :
    sqDist p q = sqDist a b *
      ((along a b p-along a b q)^2+(across a b p-across a b q)^2) := by
  have h : sqDist a b ≠ 0 := (sqDist_pos ab).ne'
  unfold along across
  field_simp [h]
  simp only [sqDist_coords]
  ring

theorem at_first (a b : Plane) : along a b a=0 ∧ across a b a=0 := by
  simp [along,across]

theorem at_second {a b : Plane} (ab : a≠b) :
    along a b b=1 ∧ across a b b=0 := by
  have h : sqDist a b ≠ 0 := (sqDist_pos ab).ne'
  constructor
  · unfold along
    apply (div_eq_iff h).2
    rw [sqDist_coords]
    ring
  · simp [across]
    <;> ring

theorem along_of_two_spokes {a b : Plane} (ab : a≠b) (p : Plane) :
    2*sqDist a b*along a b p=sqDist p a-sqDist p b+sqDist a b := by
  have h : sqDist a b ≠ 0 := (sqDist_pos ab).ne'
  unfold along
  field_simp [h]
  simp only [sqDist_coords]
  ring

theorem pinned_spoke {a b : Plane} (ab : a≠b) (p q : Plane)
    (onLine : across a b q=0) :
    sqDist p q=sqDist a b*((along a b p-along a b q)^2+(across a b p)^2) := by
  rw [normalized_distance ab p q,onLine,sub_zero]

end Erdos132.CollinearCoordinates

#print axioms Erdos132.CollinearCoordinates.normalized_distance
#print axioms Erdos132.CollinearCoordinates.at_first
#print axioms Erdos132.CollinearCoordinates.at_second
#print axioms Erdos132.CollinearCoordinates.along_of_two_spokes
#print axioms Erdos132.CollinearCoordinates.pinned_spoke
