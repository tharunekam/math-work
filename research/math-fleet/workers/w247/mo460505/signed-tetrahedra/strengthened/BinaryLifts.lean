prelude
import Init.Data.List.Lemmas
import Init.Omega
import Init.Tactics

namespace W247.BinaryLifts

def agreements (f g : Nat → Bool) : List Nat → Nat
  | [] => 0
  | i :: is => (if f i = g i then 1 else 0) + agreements f g is

theorem agreementCover (f g h : Nat → Bool) (points : List Nat) :
    points.length ≤ agreements f g points + agreements f h points + agreements g h points := by
  induction points with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    have localCover :
        1 ≤ (if f i = g i then 1 else 0) + (if f i = h i then 1 else 0) +
          (if g i = h i then 1 else 0) := by
      cases f i <;> cases g i <;> cases h i <;> decide
    simp only [List.length_cons, agreements]
    omega

/-- In a balanced 133-point model distinct planes meet in at most one
three-point line. Therefore three different binary endpoint sections cannot
be planes on the same thirteen projected directions. -/
theorem atMostTwoSections (f g h : Nat → Bool) (points : List Nat) (size : points.length = 13)
    (fg : agreements f g points ≤ 3) (fh : agreements f h points ≤ 3)
    (gh : agreements g h points ≤ 3) : False := by
  have cover := agreementCover f g h points
  omega

#print axioms atMostTwoSections
#print axioms agreementCover
end W247.BinaryLifts
