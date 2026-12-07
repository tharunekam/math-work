prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Omega

namespace OeisA67599Research

def squareBudgetPrimes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def squareBudgetPrefix (q : Nat) (omitFive : Bool) : Nat × Nat :=
  squareBudgetPrimes.foldl
    (fun r p =>
      if p < q ∧ (omitFive = false ∨ p ≠ 5) then
        (r.1 * (10 * (if p < 10 then 10 else 100)), r.2 * p ^ 2)
      else r)
    (23, 4)

theorem square_budget_without_five :
    ∀ q : Fin 37,
      q.val ∈ [3, 7, 11, 13, 17, 19, 23, 29, 31] →
      (squareBudgetPrefix q.val true).1 *
          (10 * (if q.val < 10 then 10 else 100)) <
        (squareBudgetPrefix q.val true).2 * q.val ^ 6 := by
  decide +kernel

theorem square_budget_with_five :
    ∀ q : Fin 37,
      q.val ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31] →
      (squareBudgetPrefix q.val false).1 *
          (100 * (if q.val < 10 then 10 else 100)) <
        (squareBudgetPrefix q.val false).2 * q.val ^ 10 := by
  decide +kernel

theorem square_large_prime_cutoff :
    23 * 10 ^ 27 < 37 ^ 5 * 402245102011858274169 := by
  decide +kernel

theorem ten_add_le_two_pow (k : Nat) :
    10 + k ≤ 2 ^ (k + 4) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
      change 10 + (k + 1) ≤ 2 ^ ((k + 1) + 4)
      have he : (k + 1) + 4 = (k + 4) + 1 := by omega
      rw [he, Nat.pow_succ]
      omega

theorem ten_add_le_ten_two_pow (k : Nat) :
    10 + k ≤ 10 * 2 ^ k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
      change 10 + (k + 1) ≤ 10 * 2 ^ (k + 1)
      rw [Nat.pow_succ, ← Nat.mul_assoc]
      omega

theorem cubefull_even_small_tail : 3 * 100 < 3 ^ 6 := by
  decide +kernel

theorem cubefull_even_large_tail : 10000 < 9 * 5 ^ 5 := by
  decide +kernel

theorem cubefull_odd_large_tail : 3400 < 27 * 13 ^ 2 := by
  decide +kernel

theorem cubefull_odd_seven_tail : 3400 < 27 * 7 ^ 3 := by
  decide +kernel

theorem cubefull_odd_eleven_tail : 34000 < 27 * 11 ^ 3 := by
  decide +kernel

theorem cubefull_odd_five_tail : 3400 < 27 * 5 ^ 5 := by
  decide +kernel

end OeisA67599Research
