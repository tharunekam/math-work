import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

namespace A247824Inverse

/-- Strict prime count at the price required for the next admissible index. -/
def forward (s n p cap a : ℕ) : ℕ :=
  max a (min cap (Nat.primeCounting' (s*(a+n)-p)+1))

/-- Least starting index whose next iterate reaches the given threshold.
The prime with zero-based index b−2 is the (b−1)-st prime for b≥2. -/
noncomputable def backward (s n p cap b : ℕ) : ℕ :=
  if cap<b then b else if b≤1 then 0
  else min b (((Nat.nth Nat.Prime (b-2)+p)/s+1)-n)

theorem strict_rank_iff (i x : ℕ) :
    i<Nat.primeCounting' x ↔ Nat.nth Nat.Prime i<x := by
  constructor
  · exact Nat.nth_lt_of_lt_count
  · intro h
    have rank : Nat.primeCounting' (Nat.nth Nat.Prime i+1)=i+1 :=
      Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime i
    have mono := Nat.monotone_primeCounting' (Nat.succ_le_of_lt h)
    omega

theorem affine_price_iff (s n p q a : ℕ) (hs : 0<s) :
    (q+p)/s+1-n≤a ↔ q<s*(a+n)-p := by
  have div : (q+p)/s<a+n ↔ q+p<s*(a+n) := by
    rw [Nat.div_lt_iff_lt_mul hs, Nat.mul_comm (a+n) s]
  omega

theorem backward_le_iff (s n p cap a b : ℕ) (hs : 0<s) :
    backward s n p cap b≤a ↔ b≤forward s n p cap a := by
  by_cases above : cap<b
  · simp only [backward,if_pos above,forward,le_max_iff,le_min_iff]
    omega
  by_cases tiny : b≤1
  · simp only [backward,if_neg above,if_pos tiny,forward,le_max_iff,le_min_iff]
    omega
  · simp only [backward,if_neg above,if_neg tiny,min_le_iff,forward,le_max_iff,le_min_iff]
    have price := affine_price_iff s n p (Nat.nth Nat.Prime (b-2)) a hs
    have rank := strict_rank_iff (b-2) (s*(a+n)-p)
    omega

theorem backward_iterate_iff (s n p cap : ℕ) (hs : 0<s) (t a b : ℕ) :
    (backward s n p cap)^[t] b≤a ↔ b≤(forward s n p cap)^[t] a := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih,backward_le_iff s n p cap _ _ hs,
      Function.iterate_succ_apply']

/-- The entire fibre of an iterate, with both the lower and the strict upper
boundary available by the same inverse prime computation. -/
theorem exact_fiber (s n p cap : ℕ) (hs : 0<s) (t a b : ℕ) :
    (forward s n p cap)^[t] a=b ↔
      (backward s n p cap)^[t] b≤a ∧ a<(backward s n p cap)^[t] (b+1) := by
  have lower := backward_iterate_iff s n p cap hs t a b
  have upper := backward_iterate_iff s n p cap hs t a (b+1)
  omega

theorem backward_succ_of_fixed (s n p cap T : ℕ) (hs : 0<s)
    (fix : forward s n p cap T=T) :
    backward s n p cap (T+1)=T+1 := by
  have not_le : ¬backward s n p cap (T+1)≤T := by
    rw [backward_le_iff s n p cap T (T+1) hs,fix]
    omega
  have upper : backward s n p cap (T+1)≤T+1 :=
    (backward_le_iff s n p cap (T+1) (T+1) hs).2 (le_max_left _ _)
  omega

private theorem fixed_iterate {α : Type*} (f : α → α) (a : α) (fix : f a=a) (t : ℕ) : f^[t] a=a := by
  induction t with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply,fix,ih]

/-- For a fixed terminal value T, all and only the starts between the
inverse threshold at time t and T have settled exactly at T by time t. -/
theorem fixed_fiber (s n p cap T t a : ℕ) (hs : 0<s)
    (fix : forward s n p cap T=T) :
    (forward s n p cap)^[t] a=T ↔
      (backward s n p cap)^[t] T≤a ∧ a≤T := by
  have fixedUpper := fixed_iterate (backward s n p cap) (T+1)
    (backward_succ_of_fixed s n p cap T hs fix) t
  rw [exact_fiber s n p cap hs t a T,fixedUpper]
  omega

theorem move_iff_prime_below (s n p cap a : ℕ) (ha : 1≤a) (hc : a<cap) :
    a<forward s n p cap a ↔ Nat.nth Nat.Prime (a-1)+p<s*(a+n) := by
  have rank := strict_rank_iff (a-1) (s*(a+n)-p)
  simp only [forward,lt_max_iff,lt_min_iff]
  omega

/-- Reaching a fixed terminal value from zero certifies the first index at
which the one-based prime plus p meets or exceeds the slope price. -/
theorem first_prime_crossing (s n p cap T t : ℕ) (hs : 0<s) (hp : 1≤T) (hc : T<cap)
    (reach : (forward s n p cap)^[t] 0=T) (hold : forward s n p cap T=T) :
    s*(T+n)≤Nat.nth Nat.Prime (T-1)+p ∧
      ∀ a, 1≤a → a<T → Nat.nth Nat.Prime (a-1)+p<s*(a+n) := by
  constructor
  · have price := move_iff_prime_below s n p cap T hp hc
    rw [hold] at price
    omega
  · intro a ha hat
    apply (move_iff_prime_below s n p cap a ha (hat.trans hc)).1
    by_contra! no
    have fixed : forward s n p cap a=a := le_antisymm no (le_max_left _ _)
    have atA := fixed_iterate (forward s n p cap) a fixed t
    have threshold := (backward_iterate_iff s n p cap hs t 0 T).2 (le_of_eq reach.symm)
    have cmp := (backward_iterate_iff s n p cap hs t a T).1 (threshold.trans (Nat.zero_le a))
    rw [atA] at cmp
    omega

#print axioms strict_rank_iff
#print axioms affine_price_iff
#print axioms backward_le_iff
#print axioms backward_iterate_iff
#print axioms exact_fiber
#print axioms backward_succ_of_fixed
#print axioms fixed_fiber
#print axioms first_prime_crossing
end A247824Inverse
