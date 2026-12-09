import Mathlib
import PlanarGram
import TwoContactUniqueness

namespace Erdos132.MinimumContactCycle

open Erdos132.PlanarGram

/-- Three successive equal-radius contacts satisfy an affine recurrence. -/
theorem successive_contact {o u v w : Plane} {s : ℝ}
    (positive : 0 < s)
    (first_radius : sqDist o u = s)
    (second_radius : sqDist o v = s)
    (third_radius : sqDist o w = s)
    (first_edge : sqDist u v = s)
    (second_edge : sqDist v w = s)
    (different : w ≠ u) : w = o+v-u := by
  have centers_distinct : o ≠ v := by
    intro equal
    have zero : sqDist o v = 0 := by rw [← equal]; simp [sqDist]
    linarith only [second_radius, zero, positive]
  have contacts_distinct : u ≠ o+v-u := by
    intro equal
    have horizontal := congrArg (fun p : Plane => p 0) equal
    have vertical := congrArg (fun p : Plane => p 1) equal
    change u 0 = o 0+v 0-u 0 at horizontal
    change u 1 = o 1+v 1-u 1 at vertical
    have vx : v 0 = 2*u 0-o 0 := by linarith only [horizontal]
    have vy : v 1 = 2*u 1-o 1 := by linarith only [vertical]
    have doubled : sqDist o v = 4*sqDist o u := by
      simp only [sqDist_coords]
      rw [vx, vy]
      ring
    linarith only [doubled, first_radius, second_radius, positive]
  have reflected_first : sqDist o (o+v-u) = s := by
    rw [sqDist_coords]
    change (o 0-(o 0+v 0-u 0))^2+(o 1-(o 1+v 1-u 1))^2 = s
    have edge := first_edge
    rw [sqDist_coords] at edge
    nlinarith only [edge]
  have reflected_second : sqDist v (o+v-u) = s := by
    rw [sqDist_coords]
    change (v 0-(o 0+v 0-u 0))^2+(v 1-(o 1+v 1-u 1))^2 = s
    have radius := first_radius
    rw [sqDist_coords] at radius
    nlinarith only [radius]
  have reversed_edge : sqDist v u = s := by
    simpa only [sqDist, dist_comm] using first_edge
  exact (TwoContactUniqueness.common_contact_cases centers_distinct contacts_distinct
    ⟨first_radius, reversed_edge⟩ ⟨reflected_first, reflected_second⟩
    ⟨third_radius, second_edge⟩).resolve_left different

/-- A five-cycle cannot have the same positive edge length as its five spokes. -/
theorem five_wheel_impossible (o : Plane) (p : Fin 5 → Plane) {s : ℝ}
    (positive : 0 < s) (injective : Function.Injective p)
    (radius : ∀ i, sqDist o (p i) = s)
    (edges : ∀ i : Fin 5, sqDist (p i) (p (i+1)) = s) : False := by
  have edge01 : sqDist (p 0) (p 1) = s := edges 0
  have edge12 : sqDist (p 1) (p 2) = s := edges 1
  have edge23 : sqDist (p 2) (p 3) = s := edges 2
  have edge34 : sqDist (p 3) (p 4) = s := edges 3
  have closing : sqDist (p 4) (p 0) = s := edges 4
  have second : p 2 = o+p 1-p 0 :=
    successive_contact positive (radius 0) (radius 1) (radius 2)
      edge01 edge12 (injective.ne (by decide))
  have third : p 3 = o+p 2-p 1 :=
    successive_contact positive (radius 1) (radius 2) (radius 3)
      edge12 edge23 (injective.ne (by decide))
  have fourth : p 4 = o+p 3-p 2 :=
    successive_contact positive (radius 2) (radius 3) (radius 4)
      edge23 edge34 (injective.ne (by decide))
  have reflected : p 4 = o+o-p 1 := by
    rw [fourth, third, second]
    abel
  have first_radius := radius 0
  have second_radius := radius 1
  rw [reflected, sqDist_coords] at closing
  change (o 0+o 0-p 1 0-p 0 0)^2+(o 1+o 1-p 1 1-p 0 1)^2 = s at closing
  rw [sqDist_coords] at first_radius second_radius edge01
  nlinarith only [first_radius, second_radius, edge01, closing, positive]

/-- Four planar sites cannot have one common positive pairwise distance. -/
theorem four_equidistant_impossible (p : Fin 4 → Plane) {s : ℝ}
    (positive : 0 < s)
    (edges : ∀ i j, i < j → sqDist (p i) (p j) = s) : False := by
  have gram := gram_eq_zero (p 0) (p 1) (p 2) (p 3)
  rw [edges 0 1 (by decide), edges 0 2 (by decide), edges 0 3 (by decide),
    edges 1 2 (by decide), edges 1 3 (by decide), edges 2 3 (by decide)] at gram
  unfold gramPolynomial at gram
  nlinarith only [gram, pow_pos positive 3]

/-- Two distinct centers have at most two common contacts at one radius. -/
theorem three_common_impossible {u v a b c : Plane} {s : ℝ}
    (centers_distinct : u ≠ v)
    (first_distinct : a ≠ b) (second_distinct : c ≠ a) (third_distinct : c ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s)
    (third : sqDist u c = s ∧ sqDist v c = s) : False := by
  rcases TwoContactUniqueness.common_contact_cases centers_distinct first_distinct
    first second third with equal | equal
  · exact second_distinct equal
  · exact third_distinct equal

end Erdos132.MinimumContactCycle

#print axioms Erdos132.MinimumContactCycle.successive_contact
#print axioms Erdos132.MinimumContactCycle.five_wheel_impossible
#print axioms Erdos132.MinimumContactCycle.four_equidistant_impossible
#print axioms Erdos132.MinimumContactCycle.three_common_impossible
