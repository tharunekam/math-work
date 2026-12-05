module
public import FleetResearch.W104.A401119.MersenneSlopeImage
public import Mathlib.Algebra.CharP.Two

@[expose] public section
namespace A401119.MersenneTail
open Finset A401119.MersenneSlopeImage
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {m : ℕ} [NeZero m]

def tail (r : ℕ) (i : Fin m) : K := if r ≤ i.val then 1 else 0

theorem reduce_long (hc : Fintype.card K=2^m) {r : ℕ} (hr : r≤m) (u : Kˣ) :
    A401119.MersenneSlopes.slope (m+r) u = slope (tail (K:=K) (m:=m) r) u := by
  let f (j : ℕ) := (u:K)^(2^j-1)
  have hf (j : ℕ) : f (m+j)=f j := by
    apply mul_right_cancel₀ u.ne_zero
    dsimp [f]
    simp only [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [pow_add, pow_mul, ← hc, FiniteField.pow_card]
  have hs : (∑ j ∈ range m, (if j<r then f j else 0))=∑ j ∈ range r,f j := by
    calc _ = ∑ j ∈ range r, (if j<r then f j else 0) := by
           symm
           apply Finset.sum_subset (Finset.range_mono hr)
           intro i _ hn
           simp only [mem_range] at hn
           exact if_neg hn
         _ = _ := by apply Finset.sum_congr rfl; intro j hj; simp [mem_range.mp hj]
  have htot : (∑ j ∈ range m, f j) =
      (∑ j ∈ range m, (if r≤j then f j else 0))+(∑ j ∈ range r, f j) := by
    rw [← hs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : r≤j
    · simp [h, Nat.not_lt_of_ge h]
    · simp [h,Nat.lt_of_not_ge h]
  unfold A401119.MersenneSlopes.slope
  change (∑ j ∈ range (m+r), f j)=_
  rw [Finset.sum_range_add,htot]
  simp_rw [hf]
  rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold slope tail
  simp only [ite_mul, one_mul, zero_mul]
  exact (Fin.sum_univ_eq_sum_range (fun j => if r≤j then f j else 0) m).symm

#print axioms reduce_long
end A401119.MersenneTail
