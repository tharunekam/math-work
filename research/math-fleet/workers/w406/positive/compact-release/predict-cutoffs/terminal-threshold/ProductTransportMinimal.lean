module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public section
open scoped BigOperators

namespace MathFleet.W406.Threshold

theorem product_insert {y : ℕ} {vs xs : List ℕ} {U : Finset ℕ}
    (hn : (y :: vs).Nodup)
    (seteq : (y :: vs).toFinset = insert y (xs.toFinset \ U)) :
    (∏ f∈insert y (xs.toFinset \ U),f) = (y :: vs).prod := by
  rw [← seteq]
  simpa only [List.map_id] using (List.prod_toFinset (id : ℕ → ℕ) hn)

end MathFleet.W406.Threshold
#print axioms MathFleet.W406.Threshold.product_insert
