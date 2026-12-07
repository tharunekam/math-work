import RamseyPascalKernel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos77PascalModel

open Finset

private theorem ordered_products {a b c d : ℕ} (ab : a≤b) (cd : c≤d) :
    a*d+b*c≤a*c+b*d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ab
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le cd
  nlinarith [Nat.zero_le (u*v)]

/-- Finite covariance for two decreasing profiles. Cross products let
zero entries and arbitrary integer denominators be handled literally. -/
theorem decreasing_reweight (S : Finset ℕ) (w A B : ℕ → ℕ)
    (anti : ∀ i j,i≤j → w j≤w i)
    (ratio : ∀ i j,i≤j → A j*B i≤A i*B j) :
    (∑ i∈S,w i*B i)*(∑ i∈S,A i)≤(∑ i∈S,w i*A i)*(∑ i∈S,B i) := by
  classical
  have pair (i j : ℕ) : (w i*B i)*A j+(w j*B j)*A i≤
      (w i*A i)*B j+(w j*A j)*B i := by
    rcases Nat.le_total i j with h|h
    · convert ordered_products (anti i j h) (ratio i j h) using 1 <;> ac_rfl
    · convert ordered_products (anti j i h) (ratio j i h) using 1 <;> ac_rfl
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have mixed := Finset.sum_le_sum (fun (j : ℕ) (_ : j∈S) => pair i j)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at mixed
    simp only [Finset.sum_insert hi]
    nlinarith only [ih,mixed]

end Erdos77PascalModel

#print axioms Erdos77PascalModel.decreasing_reweight
