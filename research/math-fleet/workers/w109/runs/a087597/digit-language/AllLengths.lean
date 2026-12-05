import WordBound

namespace A087597.DigitLanguage

/-- Number of accepted continuations from a digit-pair state. -/
def words (s : Nat) : Nat → Nat
  | 0 => if s = 0 then 0 else 1
  | k+1 => ((List.range 10).map (fun d => words (transition s d) k)).sum

private theorem scaled_sum {f g : Nat → Nat} {a b : Nat}
    (xs : List Nat) (h : ∀ x, a * f x ≤ b * g x) :
    a * (xs.map f).sum ≤ b * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add (h x) ih

/-- The finite exact row certificate controls every length. -/
theorem all_lengths (k s : Nat) (hs : s < 32) :
    1000000^k * words s k ≤ 8952455^k * weight s := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, words]
    cases s with
    | zero => simp
    | succ i =>
      have hi : i < 31 := Nat.lt_of_succ_lt_succ hs
      have h := List.all_eq_true.mp state_weights_positive.2 i (List.mem_range.mpr hi)
      have good : 0 < weight (i+1) := by simpa using h
      simp only [Nat.succ_ne_zero, if_false]
      exact Nat.succ_le_of_lt good
  | succ k ih =>
    have row := List.all_eq_true.mp all_row_bounds s (List.mem_range.mpr hs)
    have hr : 1000000 * rowSum s ≤ 8952455 * weight s := by simpa using row
    have aux : 1000000^k * words s (k+1) ≤ 8952455^k * rowSum s := by
      apply scaled_sum
      intro d
      apply ih
      exact Nat.lt_succ_of_le Nat.and_le_right
    calc
      1000000^(k+1) * words s (k+1) = 1000000 * (1000000^k * words s (k+1)) := by
        rw [Nat.pow_succ]; ac_rfl
      _ ≤ 1000000 * (8952455^k * rowSum s) := Nat.mul_le_mul_left _ aux
      _ = 8952455^k * (1000000 * rowSum s) := by ac_rfl
      _ ≤ 8952455^k * (8952455 * weight s) := Nat.mul_le_mul_left _ hr
      _ = 8952455^(k+1) * weight s := by rw [Nat.pow_succ]; ac_rfl

#print axioms A087597.DigitLanguage.all_lengths
end A087597.DigitLanguage
