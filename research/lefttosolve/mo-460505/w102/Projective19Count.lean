prelude
import Init.Data.Nat.Lemmas

namespace Projective19Count

def totalPoints (t : Nat) := 16*t+3
def puncturedPencils (t : Nat) := t*(8*t+1)
def totalPlanes (t : Nat) := totalPoints t * (puncturedPencils t / 9) / 19

/-- The two integer counts at a point and over all source planes restrict
the number of source planes through a line to three options when t ≤ 134. -/
theorem possible_pencils : ∀ j : Fin 135, 2 ≤ j.val →
    9 ∣ puncturedPencils j.val →
    19 ∣ totalPoints j.val * (puncturedPencils j.val / 9) →
    j.val = 19 ∨ j.val = 45 ∨ j.val = 64 :=
  of_decide_eq_true rfl

/-- A source plane contains 19 points. An ambient plane containing a
single complete source line, but no further points, contains three.
The remaining ambient planes each meet the representation in zero or one.
The two inequalities are nonnegativity of the counts of one-point and
zero-point ambient planes after eliminating the respective variables. -/
def ambientCountsPossible (q t : Nat) : Prop :=
  let v := totalPoints t
  let h := totalPlanes t
  let lineOnly := (v * (v-1) / 6) * (q+1-t)
  let incident := v * (q*q+q+1)
  t ≤ q+1 ∧ 19*h + 3*lineOnly ≤ incident ∧
    incident ≤ (q+1)*(q*q+1) + 18*h + 2*lineOnly

instance (q t : Nat) : Decidable (ambientCountsPossible q t) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem no_small_field : ∀ q : Fin 134,
    ¬ ambientCountsPossible q.val 19 ∧
    ¬ ambientCountsPossible q.val 45 ∧
    ¬ ambientCountsPossible q.val 64 :=
  of_decide_eq_true rfl

end Projective19Count

#print axioms Projective19Count.possible_pencils
#print axioms Projective19Count.no_small_field
