import BlockBudget

namespace W254

theorem setup_cost (tour : Bool) {m n : Nat} (small : m≤n) :
    (if tour then 20 else 18)+(6*m+1)+(n*(5+6*n)+4)≤25+6*n+n*(5+6*n) := by
  cases tour <;> simp <;> omega

theorem assembled_cost (tour : Bool) {k m n : Nat} (small : m≤n)
    (rounds : k≤(m-1)*roundCost n+(104+6*n)) :
    ((if tour then 20 else 18)+(6*m+1)+(n*(5+6*n)+4))+k≤programBound n := by
  have before := setup_cost tour small
  have grow := Nat.mul_le_mul_right (roundCost n) (show m-1≤n by omega)
  unfold programBound
  omega

#print axioms setup_cost
#print axioms assembled_cost
end W254
