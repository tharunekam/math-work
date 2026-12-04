import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

open scoped BigOperators

namespace MathFleet.W36

/-- The elementary product form of the union bound. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf0 : ∀ q ∈ s, 0 ≤ f q) (hf1 : ∀ q ∈ s, f q ≤ 1) :
    1 - ∑ q ∈ s, (1 - f q) ≤ ∏ q ∈ s, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha0 := hf0 a (Finset.mem_insert_self a s)
      have ha1 := hf1 a (Finset.mem_insert_self a s)
      have h0 : ∀ q ∈ s, 0 ≤ f q := fun q hq => hf0 q (Finset.mem_insert_of_mem hq)
      have h1 : ∀ q ∈ s, f q ≤ 1 := fun q hq => hf1 q (Finset.mem_insert_of_mem hq)
      have hi := ih h0 h1
      have hsum : 0 ≤ ∑ q ∈ s, (1 - f q) :=
        Finset.sum_nonneg fun q hq => sub_nonneg.mpr (h1 q hq)
      have hmul := mul_le_mul_of_nonneg_left hi ha0
      have herr := mul_nonneg (sub_nonneg.mpr ha1) hsum
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      nlinarith

theorem prod_nat_lt_prod_succ {s : Finset ℕ} (hs : s.Nonempty)
    (hpos : ∀ q ∈ s, 0 < q) :
    ∏ q ∈ s, q < ∏ q ∈ s, (q + 1) := by
  exact Finset.prod_lt_prod_of_nonempty hpos (fun q _ => Nat.lt_succ_self q) hs

#print axioms one_sub_sum_le_prod
#print axioms prod_nat_lt_prod_succ

end MathFleet.W36

