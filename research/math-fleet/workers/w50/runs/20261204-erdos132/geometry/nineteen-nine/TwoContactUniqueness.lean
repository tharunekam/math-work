import Mathlib
import PlanarGram
import InducedPartners

namespace Erdos132.TwoContactUniqueness

open Erdos132.PlanarGram

private def chart (p : Plane) : InducedPartners.Point := (p 0, p 1)

private theorem chart_square (p q : Plane) :
    InducedPartners.sq (chart p) (chart q) = sqDist p q := by
  rw [sqDist_coords]
  rfl

private theorem chart_injective : Function.Injective chart := by
  intro p q equal
  have first : p 0 = q 0 := congrArg Prod.fst equal
  have second : p 1 = q 1 := congrArg Prod.snd equal
  ext i
  fin_cases i
  · exact first
  · exact second

/-- Two distinct intersections of two equal-radius circles determine their
chord length from the distance between the centers. -/
theorem contact_chord_sum {u v a b : Plane} {s : ℝ}
    (centers_distinct : u ≠ v) (contacts_distinct : a ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s) :
    sqDist u v + sqDist a b = 4*s := by
  have gram := gram_eq_zero u v a b
  rw [first.1, first.2, second.1, second.2] at gram
  have factor : 2 * sqDist u v * sqDist a b *
      (4*s - sqDist u v - sqDist a b) = 0 := by
    unfold gramPolynomial at gram
    linear_combination gram
  have positive : 0 < 2 * sqDist u v * sqDist a b :=
    mul_pos (mul_pos (by norm_num) (sqDist_pos centers_distinct))
      (sqDist_pos contacts_distinct)
  have zero := (mul_eq_zero.mp factor).resolve_left (ne_of_gt positive)
  linarith only [zero]

/-- Every common contact equals one of two distinct prescribed contacts. -/
theorem common_contact_cases {u v a b p : Plane} {s : ℝ}
    (centers_distinct : u ≠ v) (contacts_distinct : a ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s)
    (point : sqDist u p = s ∧ sqDist v p = s) : p = a ∨ p = b := by
  by_cases same : p = a
  · exact Or.inl same
  have equal := InducedPartners.three_common (chart u) (chart v)
    (chart a) (chart b) (chart p)
    (by simpa only [chart_square] using sqDist_pos centers_distinct)
    (by simpa only [chart_square] using first)
    (by simpa only [chart_square] using second)
    (by simpa only [chart_square] using point)
    (fun h => contacts_distinct (chart_injective h))
    (fun h => same (chart_injective h).symm)
  exact Or.inr (chart_injective equal).symm

/-- Every pair in the intersection of the two closed disks has separation
at most the chord between their two common contacts. -/
theorem diameter_bound {u v a b p q : Plane} {s : ℝ}
    (centers_distinct : u ≠ v) (contacts_distinct : a ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s)
    (inside : sqDist u p ≤ s ∧ sqDist u q ≤ s ∧
      sqDist v p ≤ s ∧ sqDist v q ≤ s) :
    sqDist p q ≤ sqDist a b := by
  have chord := contact_chord_sum centers_distinct contacts_distinct first second
  have cross := InducedPartners.four_cross_sum (chart u) (chart v) (chart p) (chart q)
  simp only [chart_square] at cross
  have x := sq_nonneg ((chart u).1 + (chart v).1 - (chart p).1 - (chart q).1)
  have y := sq_nonneg ((chart u).2 + (chart v).2 - (chart p).2 - (chart q).2)
  rcases inside with ⟨up, uq, vp, vq⟩
  linarith only [chord, cross, x, y, up, uq, vp, vq]

/-- Equality in the disk-intersection diameter bound forces both endpoints
to be the two prescribed common contacts. -/
theorem diameter_pair_cases {u v a b p q : Plane} {s : ℝ}
    (centers_distinct : u ≠ v) (contacts_distinct : a ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s)
    (inside : sqDist u p ≤ s ∧ sqDist u q ≤ s ∧
      sqDist v p ≤ s ∧ sqDist v q ≤ s)
    (large : sqDist a b ≤ sqDist p q) :
    (p = a ∨ p = b) ∧ (q = a ∨ q = b) := by
  have chord := contact_chord_sum centers_distinct contacts_distinct first second
  have cross := InducedPartners.four_cross_sum (chart u) (chart v) (chart p) (chart q)
  simp only [chart_square] at cross
  have x := sq_nonneg ((chart u).1 + (chart v).1 - (chart p).1 - (chart q).1)
  have y := sq_nonneg ((chart u).2 + (chart v).2 - (chart p).2 - (chart q).2)
  rcases inside with ⟨up, uq, vp, vq⟩
  have first_contact : sqDist u p = s ∧ sqDist v p = s :=
    ⟨by linarith only [chord, cross, x, y, up, uq, vp, vq, large],
     by linarith only [chord, cross, x, y, up, uq, vp, vq, large]⟩
  have second_contact : sqDist u q = s ∧ sqDist v q = s :=
    ⟨by linarith only [chord, cross, x, y, up, uq, vp, vq, large],
     by linarith only [chord, cross, x, y, up, uq, vp, vq, large]⟩
  exact ⟨common_contact_cases centers_distinct contacts_distinct first second first_contact,
    common_contact_cases centers_distinct contacts_distinct first second second_contact⟩

/-- If every member has a diameter mate in the set, two distinct observers
with the same two contacts force the set to contain at most two points. -/
theorem endpoint_card_le_two {S : Finset Plane} {u v a b : Plane} {s d : ℝ}
    (centers_distinct : u ≠ v) (contacts_distinct : a ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s)
    (contact_bound : sqDist a b ≤ d)
    (inside_u : ∀ p ∈ S, sqDist u p ≤ s)
    (inside_v : ∀ p ∈ S, sqDist v p ≤ s)
    (diameter_mate : ∀ p ∈ S, ∃ q ∈ S, sqDist p q = d) : S.card ≤ 2 := by
  classical
  have subset : S ⊆ {a, b} := by
    intro p member
    obtain ⟨q, mate_member, distance⟩ := diameter_mate p member
    have pair := diameter_pair_cases centers_distinct contacts_distinct first second
      ⟨inside_u p member, inside_u q mate_member,
       inside_v p member, inside_v q mate_member⟩
      (by simpa only [distance] using contact_bound)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using pair.1
  simpa [contacts_distinct] using Finset.card_le_card subset

/-- In a diameter-endpoint set of at least three points, the observer is
uniquely determined by two common contacts and the upper spoke bound. -/
theorem observer_unique {S : Finset Plane} {u v a b : Plane} {s d : ℝ}
    (many_endpoints : 3 ≤ S.card) (contacts_distinct : a ≠ b)
    (first : sqDist u a = s ∧ sqDist v a = s)
    (second : sqDist u b = s ∧ sqDist v b = s)
    (contact_bound : sqDist a b ≤ d)
    (inside_u : ∀ p ∈ S, sqDist u p ≤ s)
    (inside_v : ∀ p ∈ S, sqDist v p ≤ s)
    (diameter_mate : ∀ p ∈ S, ∃ q ∈ S, sqDist p q = d) : u = v := by
  by_contra distinct
  have bound := endpoint_card_le_two distinct contacts_distinct first second
    contact_bound inside_u inside_v diameter_mate
  omega

end Erdos132.TwoContactUniqueness

#print axioms Erdos132.TwoContactUniqueness.contact_chord_sum
#print axioms Erdos132.TwoContactUniqueness.common_contact_cases
#print axioms Erdos132.TwoContactUniqueness.diameter_bound
#print axioms Erdos132.TwoContactUniqueness.diameter_pair_cases
#print axioms Erdos132.TwoContactUniqueness.endpoint_card_le_two
#print axioms Erdos132.TwoContactUniqueness.observer_unique
