import Geometry

namespace Erdos132.ReplacementRows
open Finset Erdos132.SixGeometry
open scoped Classical

/-- If replacing one site preserves the count of its distance from every
common site in that site's row, then all common sites lie on the
perpendicular bisector of the two possible replacements. -/
theorem collinear_of_matching_rows (S : Finset Plane) {p q : Plane}
    (hp : p ∉ S) (pq : p ≠ q)
    (counts : ∀ z ∈ S,
      ((insert p S).filter (fun w => dist z w = dist z p)).card =
      ((insert q S).filter (fun w => dist z w = dist z p)).card) :
    Collinear ℝ (S : Set Plane) := by
  classical
  apply collinear_of_equidistant pq
  intro z hz
  by_contra ne
  have eq := counts z hz
  simp [Finset.filter_insert,Ne.symm ne,hp] at eq

/-- A common core of two degree-regular extensions must already determine
at least one fewer distance than the number of common sites. -/
theorem spectrum_bound (S : Finset Plane) {p q : Plane} (hp : p ∉ S) (pq : p ≠ q)
    (counts : ∀ z ∈ S, ∀ d : ℝ,
      ((insert p S).filter (fun w => dist z w = d)).card =
      ((insert q S).filter (fun w => dist z w = d)).card) :
    S.card - 1 ≤ (S.offDiag.image (fun e => dist e.1 e.2)).card := by
  have line := collinear_of_matching_rows S hp pq (fun z hz => counts z hz (dist z p))
  simpa only [Erdos132.CollinearRare.rare_eq_realized S line] using
    Erdos132.CollinearRare.pred_card_le_rare S line

/-- Two nine-site extensions that match at each common site's distance
counts cannot share an eight-site core with only four possible distances. -/
theorem no_four_length_overlap (S : Finset Plane) {p q : Plane} (hp : p ∉ S)
    (pq : p ≠ q) (card8 : S.card = 8)
    (few : (S.offDiag.image (fun e => dist e.1 e.2)).card ≤ 4)
    (counts : ∀ z ∈ S, ∀ d : ℝ,
      ((insert p S).filter (fun w => dist z w = d)).card =
      ((insert q S).filter (fun w => dist z w = d)).card) : False := by
  have bound := spectrum_bound S hp pq counts
  omega

end Erdos132.ReplacementRows

#print axioms Erdos132.ReplacementRows.collinear_of_matching_rows
#print axioms Erdos132.ReplacementRows.spectrum_bound
#print axioms Erdos132.ReplacementRows.no_four_length_overlap
