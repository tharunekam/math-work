import Mathlib.Algebra.BigOperators.Group.List.Basic
import Lean.Elab.Tactic.Omega

namespace E1052.PrimaryHeight

/-- A list of at most k factors bounded above by B has product at most B^k. -/
theorem product_at_most (B : ℕ) (hB : 0 < B) (k : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ k) (hf : ∀ p ∈ xs, p ≤ B) : xs.prod ≤ B ^ k := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => simp at hlen
  | succ k ih =>
    cases xs with
    | nil =>
      change 1 ≤ B ^ (k + 1)
      exact Nat.pow_pos hB
    | cons x xs =>
      have hx : x ≤ B := hf x (by simp)
      have hxs : xs.prod ≤ B ^ k := by
        apply ih xs
        · exact Nat.le_of_succ_le_succ hlen
        · intro p hp
          exact hf p (List.mem_cons_of_mem x hp)
      rw [List.prod_cons, Nat.pow_succ, Nat.mul_comm (B ^ k) B]
      exact Nat.mul_le_mul hx hxs

/-- A product above the joint bound forces a factor above its individual bound. -/
theorem some_factor_large (B : ℕ) (hB : 0 < B) (k : ℕ) (xs : List ℕ)
    (hlen : xs.length ≤ k) (hprod : B ^ k < xs.prod) : ∃ p ∈ xs, B < p := by
  by_contra h
  have hall : ∀ p ∈ xs, p ≤ B := by
    intro p hp
    apply Nat.le_of_not_gt
    intro hgt
    exact h ⟨p, hp, hgt⟩
  exact (Nat.not_lt_of_ge (product_at_most B hB k xs hlen hall)) hprod

/-- The minimal F layer cannot consist of three 69-bit factors. -/
theorem F_layer_exceeds_three (xs : List ℕ) (hlen : xs.length ≤ 3)
    (hprod : (1238926361552897 ^ 8 + 1) / 2 ≤ xs.prod) :
    ∃ p ∈ xs, 2 ^ 69 < p := by
  apply some_factor_large (2 ^ 69) (by decide) 3 xs hlen
  exact lt_of_lt_of_le (by decide : (2 ^ 69 : ℕ) ^ 3 <
    (1238926361552897 ^ 8 + 1) / 2) hprod

end E1052.PrimaryHeight
