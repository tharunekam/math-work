import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos77Greedy

open Finset

/-- A centered integer deviation strictly above N L contributes more
than its linear term plus the allowed constant to the squared moment. -/
theorem integer_point_cost (N L C z : ℤ) (np : 0<N) (lp : 1≤L) (radius : C≤L*(L-1))
    (out : N*L<z) : N*N*C+N*z < z*z := by
  have nl : N≤N*L := by simpa only [mul_one] using mul_le_mul_of_nonneg_left lp np.le
  have hp : 0 < (z-N*L)*(z+N*L-N) := mul_pos (by omega) (by omega)
  have remainder : 0 ≤ (N*N)*(L*(L-1)-C) :=
    mul_nonneg (mul_nonneg np.le np.le) (by omega)
  nlinarith

/-- Extract a vertex directly from an integer centered second moment.
There is no diagonalization, square root, or real-valued inequality in
this selection lemma. -/
theorem exists_small_deviation {V : Type*} [Fintype V] (S : Finset V) (hS : S.Nonempty)
    (N L C : ℤ) (np : 0<N) (lp : 1≤L) (radius : C≤L*(L-1)) (z : V→ℤ)
    (moment : (∑ x,z x*z x) ≤ (S.card:ℤ)*(N*N*C) + N*(∑ x∈S,z x)) :
    ∃ x∈S,z x≤N*L := by
  classical
  by_contra! all
  have costs (x : V) (hx : x∈S) := integer_point_cost N L C (z x) np lp radius (all x hx)
  obtain ⟨u,hu⟩ := hS
  have strict := Finset.sum_lt_sum (fun x hx => (costs x hx).le) ⟨u,hu,costs u hu⟩
  have subset : (∑ x∈S,z x*z x)≤∑ x,z x*z x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ => mul_self_nonneg (z x))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at strict
  exact (not_lt_of_ge moment) (strict.trans_le subset)

end Erdos77Greedy

#print axioms Erdos77Greedy.integer_point_cost
#print axioms Erdos77Greedy.exists_small_deviation
