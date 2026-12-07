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
  have prodList (zs : List ℕ) (nodup : zs.Nodup) :
      (∏ f ∈ zs.toFinset, f) = zs.prod := by simp [List.prod_toFinset _ nodup]
  exact prodList (y :: vs) hn

end MathFleet.W406.Threshold
#print axioms MathFleet.W406.Threshold.product_insert
