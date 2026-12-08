module
prelude
public import Init.Data.Nat.Lemmas
public import Init.ByCases
public import Init.Omega

@[expose] public section

namespace FiniteCapacity

/-- An injection from the first K natural numbers into the first d numbers gives K ≤ d. -/
theorem capacity {K d : Nat} (f : Nat → Nat) (bound : ∀ i, i < K → f i < d)
    (injective : ∀ i, i < K → ∀ j, j < K → f i = f j → i = j) : K ≤ d := by
  induction K generalizing d f with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have last : f k < d := bound k (Nat.lt_succ_self k)
    have diff (i : Nat) (hi : i < k) : f i ≠ f k := by
      intro eq
      exact (Nat.ne_of_lt hi) (injective i (by omega) k (by omega) eq)
    let g := fun i => if f i < f k then f i else f i - 1
    have bounded (i : Nat) (hi : i < k) : g i < d - 1 := by
      have top := bound i (by omega)
      by_cases small : f i < f k
      · simp only [g, if_pos small]
        omega
      · simp only [g, if_neg small]
        have ne := diff i hi
        omega
    have unique (i : Nat) (hi : i < k) (j : Nat) (hj : j < k) (eq : g i = g j) : i = j := by
      apply injective i (by omega) j (by omega)
      have ine := diff i hi
      have jne := diff j hj
      by_cases li : f i < f k
      · by_cases lj : f j < f k
        · simpa only [g, if_pos li, if_pos lj] using eq
        · simp only [g, if_pos li, if_neg lj] at eq
          omega
      · by_cases lj : f j < f k
        · simp only [g, if_neg li, if_pos lj] at eq
          omega
        · simp only [g, if_neg li, if_neg lj] at eq
          omega
    have lower : k ≤ d - 1 := ih g bounded unique
    omega

end FiniteCapacity
