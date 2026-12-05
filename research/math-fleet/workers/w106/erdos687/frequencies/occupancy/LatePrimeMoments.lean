module

public import LatePrimeCRT
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace Fleet687.LatePrime

open scoped BigOperators

private theorem split_choose_deletion (k j : ℕ) :
    k * (k - 1).choose j + j * k.choose j = k * k.choose j := by
  cases k with
  | zero => cases j <;> simp
  | succ k =>
    cases j with
    | zero => simp
    | succ j =>
      change (k + 1) * k.choose (j + 1) + (j + 1) * (k + 1).choose (j + 1) =
        (k + 1) * (k + 1).choose (j + 1)
      calc
        _ = (k + 1) * (k.choose (j + 1) + k.choose j) := by
          rw [Nat.mul_comm (j + 1), ← Nat.add_one_mul_choose_eq k j, Nat.mul_add]
        _ = _ := by rw [Nat.add_comm (k.choose (j + 1)), ← Nat.choose_succ_succ']

/-- A single uniformly placed deletion multiplies the unnormalized count of
`j`-element subsets by `q-j`. The formula includes orders exceeding `q`. -/
theorem choose_lifted_eq (q k j : ℕ) (hk : k ≤ q) :
    (q - k) * k.choose j + k * (k - 1).choose j = (q - j) * k.choose j := by
  by_cases hj : j ≤ q
  · have lhs : ((q - k) * k.choose j + k * (k - 1).choose j) + j * k.choose j =
        q * k.choose j := by
      rw [Nat.add_assoc, split_choose_deletion, ← Nat.add_mul, Nat.sub_add_cancel hk]
    have rhs : (q - j) * k.choose j + j * k.choose j = q * k.choose j := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hj]
    exact Nat.add_right_cancel (lhs.trans rhs.symm)
  · have lo : k < j := by omega
    have prev : k - 1 < j := by omega
    simp [Nat.choose_eq_zero_of_lt lo, Nat.choose_eq_zero_of_lt prev]

/-- For each old phase, summing the binomial moment of its coprime-site
counts over all CRT extensions multiplies the old moment by `q-j`. -/
theorem prime_window_binomial_moment {q : ℕ} [NeZero q] (hq : q.Prime) (N a : ℕ)
    (cop : N.Coprime q) (sites : Finset ℕ) (short : ∀ i ∈ sites, i < q) (j : ℕ) :
    let k := (sites.filter fun i => (i + a).Coprime N).card
    (∑ r : ZMod q, ((sites.filter (fun i => (i + a + r.val * N).Coprime (N * q))).card).choose j) =
      (q - j) * k.choose j := by
  let S := sites.filter (fun i => (i + a).Coprime N)
  have sub : S ⊆ Finset.range q :=
    fun i hi => Finset.mem_range.mpr (short i (Finset.mem_filter.mp hi).1)
  have hk : S.card ≤ q := by simpa using Finset.card_le_card sub
  exact (prime_window_lift hq N a cop sites short (fun k => k.choose j)).trans
    (choose_lifted_eq q S.card j hk)

/-- Summing over all old phases gives the moment identity for the full
period, indexed by an old phase and its CRT extension. -/
theorem prime_window_binomial_period {q : ℕ} [NeZero q] (hq : q.Prime) (N : ℕ)
    (cop : N.Coprime q) (sites : Finset ℕ) (short : ∀ i ∈ sites, i < q) (j : ℕ) :
    (∑ a ∈ Finset.range N, ∑ r : ZMod q,
      ((sites.filter (fun i => (i + a + r.val * N).Coprime (N * q))).card).choose j) =
      (q - j) * ∑ a ∈ Finset.range N,
        ((sites.filter (fun i => (i + a).Coprime N)).card).choose j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => prime_window_binomial_moment hq N a cop sites short j

end Fleet687.LatePrime

#print axioms Fleet687.LatePrime.choose_lifted_eq
#print axioms Fleet687.LatePrime.prime_window_binomial_moment
#print axioms Fleet687.LatePrime.prime_window_binomial_period
