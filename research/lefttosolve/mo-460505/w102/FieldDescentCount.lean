prelude
import Init.Data.Nat.Lemmas

namespace FieldDescentCount

/-- For a three-point line in a nineteen-point-plane design embedded in
PG(3,11), t counts the planes through the line, v = 16t+3, and a point
is on t(8t+1)/9 planes. These two required divisibilities are incompatible. -/
theorem order_eleven : ∀ j : Fin 13, 2 ≤ j.val →
    ¬ (9 ∣ j.val * (8 * j.val + 1) ∧
       19 ∣ (16 * j.val + 3) * (j.val * (8 * j.val + 1) / 9)) :=
  of_decide_eq_true rfl

end FieldDescentCount

#print axioms FieldDescentCount.order_eleven
