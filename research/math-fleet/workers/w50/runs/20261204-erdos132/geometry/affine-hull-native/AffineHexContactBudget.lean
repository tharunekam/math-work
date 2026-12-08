import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.AffineHull
open Finset

/-- A repeated contact belongs to exactly one column of the rectangle:
each vertical pair contributes at most one repeated incidence. -/
theorem hex_rectangular_contact_budget {α : Type*} [DecidableEq α]
    (leftUp leftDown rightUp rightDown : Finset α)
    (separate : Disjoint (leftUp ∪ leftDown) (rightUp ∪ rightDown))
    (left : (leftUp ∩ leftDown).card ≤ 1) (right : (rightUp ∩ rightDown).card ≤ 1) :
    leftUp.card + leftDown.card + rightUp.card + rightDown.card ≤
      ((leftUp ∪ leftDown) ∪ (rightUp ∪ rightDown)).card + 2 := by
  have hl := card_union_add_card_inter leftUp leftDown
  have hr := card_union_add_card_inter rightUp rightDown
  rw [card_union_of_disjoint separate]
  omega

theorem hex_excess_contact_bound {α : Type*} [DecidableEq α]
    (leftUp leftDown rightUp rightDown : Finset α)
    (separate : Disjoint (leftUp ∪ leftDown) (rightUp ∪ rightDown))
    (left : (leftUp ∩ leftDown).card ≤ 1) (right : (rightUp ∩ rightDown).card ≤ 1) :
    leftUp.card + leftDown.card + rightUp.card + rightDown.card -
      ((leftUp ∪ leftDown) ∪ (rightUp ∪ rightDown)).card ≤ 2 := by
  have bound := hex_rectangular_contact_budget leftUp leftDown rightUp rightDown separate left right
  omega

theorem no_abundant_tied_hex {t j u : Nat} (sides : t ≤ 3) (contacts : j ≤ 2) :
    ¬ (7+u ≤ t+j) := by omega

theorem no_abundant_tied_odd {h t j u : Nat} (order : 5 ≤ h) (chords : t ≤ 2) (contacts : j ≤ 3) :
    ¬ (h+1+u ≤ t+j) := by omega

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.hex_rectangular_contact_budget
#print axioms Erdos132.AffineHull.hex_excess_contact_bound
#print axioms Erdos132.AffineHull.no_abundant_tied_hex
#print axioms Erdos132.AffineHull.no_abundant_tied_odd
