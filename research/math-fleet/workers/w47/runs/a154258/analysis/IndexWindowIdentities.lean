import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace A154258.IndexWindow
open scoped BigOperators

theorem square_difference (d : ℕ) (k : ℤ) :
    Int.fib (((2*d : ℕ) : ℤ) + k)^2 - Int.fib k^2 =
      Int.fib ((2*d : ℕ) : ℤ) * Int.fib (((2*d : ℕ) : ℤ) + 2*k) := by
  have h := Int.fib_add_sq_sub_fib_mul_fib_add_two_mul ((2*d : ℕ) : ℤ) k
  have sign : (-1 : ℤ) ^ (2*d) = 1 := by rw [pow_mul]; norm_num
  have h' : Int.fib (((2*d : ℕ) : ℤ) + k)^2 -
      Int.fib ((2*d : ℕ) : ℤ) * Int.fib (((2*d : ℕ) : ℤ) + 2*k) = Int.fib k^2 := by
    simpa only [Int.natAbs_natCast, sign, one_mul] using h
  linarith only [h']

theorem linear_difference (u v : ℤ) (hv : Even v) :
    Int.fib (u+v) - Int.fib (u-v) = (Int.fib (u-1) + Int.fib (u+1)) * Int.fib v := by
  have pred : ¬ Even (v-1) := by
    obtain ⟨a,ha⟩ := hv
    rintro ⟨b,hb⟩
    omega
  have hn : Int.fib (-v) = -Int.fib v := by rw [Int.fib_neg, if_pos hv]
  have hn' : Int.fib (-v+1) = Int.fib (v-1) := by
    rw [show -v+1 = -(v-1) by ring, Int.fib_neg, if_neg pred]
  have fib_step (n : ℤ) : Int.fib (n+1) = Int.fib (n-1) + Int.fib n := by
    simpa only [show n-1+2=n+1 by ring, show n-1+1=n by ring] using Int.fib_add_two (n-1)
  rw [Int.fib_add u v, sub_eq_add_neg u v, Int.fib_add u (-v), hn, hn', fib_step u, fib_step v]
  ring

theorem residue_cross_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    2 * (∑ i ∈ s, a i * b i) ≤ (∑ i ∈ s, (a i)^2) + (∑ i ∈ s, (b i)^2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (a i - b i)]

end A154258.IndexWindow
#print axioms A154258.IndexWindow.square_difference
#print axioms A154258.IndexWindow.linear_difference
#print axioms A154258.IndexWindow.residue_cross_bound
