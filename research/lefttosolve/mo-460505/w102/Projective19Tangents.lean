prelude
import Projective19Count

namespace Projective19Count

theorem medium_pencils : ∀ j : Fin 145, 2 ≤ j.val →
    9 ∣ puncturedPencils j.val →
    19 ∣ totalPoints j.val * (puncturedPencils j.val / 9) →
    j.val = 19 ∨ j.val = 45 ∨ j.val = 64 :=
  of_decide_eq_true rfl

theorem medium_field : ∀ j : Fin 10,
    ¬ ambientCountsPossible (134+j.val) 45 ∧ ¬ ambientCountsPossible (134+j.val) 64 :=
  of_decide_eq_true rfl

/-- At a point of a 307-point candidate, projection gives a (153,9)-set.
Each exterior point is on a multiple of nine tangents. For q=134,135 the
pencil bound permits at most 126 tangents. For q=136 through 143 the
nonnegative product (i−126)(i−135) gives the displayed second moment. -/
def tangentsPossible (q : Nat) : Prop :=
  let d := q+1-19
  let e := q*q+q+1-153
  let t₁ := 153*d*q
  let t₂ := 153*152*d*d+t₁
  (q ≤ 135 → t₁ ≤ 126*e) ∧ 261*t₁ ≤ t₂ + (126*135)*e

instance (q : Nat) : Decidable (tangentsPossible q) :=
  inferInstanceAs (Decidable ((_ → _) ∧ _))

theorem no_medium_tangents : ∀ j : Fin 10, ¬ tangentsPossible (134+j.val) :=
  of_decide_eq_true rfl

end Projective19Count

#print axioms Projective19Count.medium_pencils
#print axioms Projective19Count.medium_field
#print axioms Projective19Count.no_medium_tangents
