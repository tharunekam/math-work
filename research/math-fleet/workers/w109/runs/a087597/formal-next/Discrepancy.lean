import OMAStatements.S_oeis_a087597

namespace A087597.Discrepancy

open OMA.S_oeis_a087597

/-- Transition for the decimal prefix discrepancy after seeing the adjacent digits b,a. -/
def step (e b a : ℤ) := 10 * e + |b - a| - b

theorem transition_bounds (e b a : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 9)
    (ha : 0 ≤ a) (ha' : a ≤ 9) :
    10 * e - 9 ≤ step e b a ∧ step e b a ≤ 10 * e + 9 := by
  unfold step
  by_cases h : 0 ≤ b - a
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (lt_of_not_ge h)]; omega

theorem zero_preserved (b a : ℤ) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    step 0 b a = 0 ↔ a = 0 ∨ a = 2 * b := by
  unfold step
  by_cases h : 0 ≤ b - a
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (lt_of_not_ge h)]; omega

theorem positive_one_preserved (b a : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 9)
    (ha : 0 ≤ a) (ha' : a ≤ 9) : step 1 b a = 1 ↔ b = 9 ∧ a = 9 := by
  unfold step
  by_cases h : 0 ≤ b - a
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (lt_of_not_ge h)]; omega

theorem negative_one_preserved (b a : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 9)
    (ha : 0 ≤ a) (ha' : a ≤ 9) : step (-1) b a = -1 ↔ b = 0 ∧ a = 9 := by
  unfold step
  by_cases h : 0 ≤ b - a
  · rw [abs_of_nonneg h]; omega
  · rw [abs_of_neg (lt_of_not_ge h)]; omega

theorem escape_growth (e b a : ℤ) (hb : 0 ≤ b) (hb' : b ≤ 9)
    (ha : 0 ≤ a) (ha' : a ≤ 9) (he : 2 ≤ |e|) :
    10 * (|e| - 1) ≤ |step e b a| - 1 := by
  have h := transition_bounds e b a hb hb' ha ha'
  by_cases h₁ : 0 ≤ e <;> by_cases h₂ : 0 ≤ step e b a
  · rw [abs_of_nonneg h₁, abs_of_nonneg h₂]; omega
  · rw [abs_of_nonneg h₁, abs_of_neg (lt_of_not_ge h₂)]; omega
  · rw [abs_of_neg (lt_of_not_ge h₁), abs_of_nonneg h₂]; omega
  · rw [abs_of_neg (lt_of_not_ge h₁), abs_of_neg (lt_of_not_ge h₂)]; omega


theorem adjacent_append (x a : ℕ) (hx : 0 < x) (ha : a < 10) :
    a040115 (a + 10 * x) =
      Int.natAbs ((a : ℤ) - ↑(x % 10)) + 10 * a040115 x := by
  unfold a040115
  rw [Nat.digits_add 10 (by decide) a x ha (Or.inr (by omega))]
  rw [Nat.digits_def' (by decide : 1 < 10) hx]
  rfl

/-- Discrepancy of the exact canonical adjacent-difference number. -/
def discrepancy (x : ℕ) : ℤ := (a040115 x : ℤ) - ↑(x / 10)

theorem discrepancy_append (x a : ℕ) (hx : 0 < x) (ha : a < 10) :
    discrepancy (a + 10 * x) = step (discrepancy x) ↑(x % 10) a := by
  unfold discrepancy step
  rw [adjacent_append x a hx ha]
  have hd : (a + 10 * x) / 10 = x := by omega
  rw [hd]
  push_cast
  rw [Int.natCast_natAbs, abs_sub_comm (a : ℤ) ↑(x % 10)]
  have hsplit : (x : ℤ) = ↑(x % 10) + 10 * ↑(x / 10) := by omega
  omega

end A087597.Discrepancy
