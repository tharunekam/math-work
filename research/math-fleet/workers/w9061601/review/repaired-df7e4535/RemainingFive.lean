import Mathlib

namespace MordellIndependentExamples

private theorem no_square_mod (m : ℕ) [NeZero m] (n h : ℤ)
    (obs : ∀ u : ZMod m, u ^ 2 ≠ (n : ZMod m)) (e : h ^ 2 = n) : False := by
  apply obs (h : ZMod m)
  simpa only [Int.cast_pow] using congrArg (fun z : ℤ => (z : ZMod m)) e

private theorem no_two (h K : ℤ) (hK₀ : 0 ≤ K) (hK₆ : K ≤ 6)
    (e : h ^ 2 = 82 * K ^ 2 + 8 ∨ h ^ 2 = 82 * K ^ 2 - 8) : False := by
  interval_cases K <;> rcases e with e | e
  · exact no_square_mod 3 (8) h (by decide +kernel) e
  · exact no_square_mod 5 (-8) h (by decide +kernel) (by norm_num at e; exact e)
  · exact no_square_mod 4 (90) h (by decide +kernel) e
  · exact no_square_mod 3 (74) h (by decide +kernel) e
  · exact no_square_mod 9 (336) h (by decide +kernel) e
  · exact no_square_mod 3 (320) h (by decide +kernel) e
  · exact no_square_mod 3 (746) h (by decide +kernel) e
  · exact no_square_mod 4 (730) h (by decide +kernel) e
  · exact no_square_mod 9 (1320) h (by decide +kernel) e
  · exact no_square_mod 3 (1304) h (by decide +kernel) e
  · exact no_square_mod 4 (2058) h (by decide +kernel) e
  · exact no_square_mod 3 (2042) h (by decide +kernel) e
  · exact no_square_mod 3 (2960) h (by decide +kernel) e
  · exact no_square_mod 11 (2944) h (by decide +kernel) e

private theorem nine_norm (h K : ℤ) (hK₀ : 0 ≤ K) (hK₆ : K ≤ 6)
    (e : h ^ 2 = 82 * K ^ 2 + 729 ∨ h ^ 2 = 82 * K ^ 2 - 729) :
    (K = 0 ∧ h ^ 2 = 729) ∨ (K = 3 ∧ h ^ 2 = 9) := by
  interval_cases K <;> rcases e with e | e
  · exact Or.inl ⟨rfl, e⟩
  · exfalso; exact no_square_mod 4 (-729) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 4 (811) h (by decide +kernel) e
  · exfalso; exact no_square_mod 5 (-647) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 5 (1057) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (-401) h (by decide +kernel) (by norm_num at e; exact e)
  · exfalso; exact no_square_mod 4 (1467) h (by decide +kernel) e
  · exact Or.inr ⟨rfl, e⟩
  · exfalso; exact no_square_mod 11 (2041) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (583) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (2779) h (by decide +kernel) e
  · exfalso; exact no_square_mod 7 (1321) h (by decide +kernel) e
  · exfalso; exact no_square_mod 7 (3681) h (by decide +kernel) e
  · exfalso; exact no_square_mod 4 (2223) h (by decide +kernel) e

private theorem reduce_abs (a b : ℤ) (hb : b ≠ 0)
    (hn : -1 ≤ a*a-82*b*b ∧ a*a-82*b*b ≤ 1) :
    |a-9*b| < |b| ∨ |a+9*b| < |b| := by
  have bp : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
  have bn : 1 ≤ |b| * |b| := by nlinarith [mul_self_le_mul_self (show (0:ℤ) ≤ 1 by decide) bp]
  have hab : -1 ≤ |a| ^2-82 * |b| ^2 ∧ |a| ^2-82 * |b| ^2 ≤ 1 := by
    simp only [sq_abs]
    simpa only [sq, mul_assoc] using hn
  have low : 8 * |b| < |a| := by
    by_contra! h
    have hs := mul_self_le_mul_self (abs_nonneg a) h
    nlinarith [hab.1]
  have high : |a| < 10 * |b| := by
    by_contra! h
    have hs := mul_self_le_mul_self (show 0 ≤ 10 * |b| by positivity) h
    nlinarith [hab.2]
  by_cases ha : 0 ≤ a
  · by_cases hb' : 0 ≤ b
    · rw [abs_of_nonneg ha, abs_of_nonneg hb'] at low high
      left
      rw [abs_of_nonneg hb']
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · rw [abs_of_nonneg ha, abs_of_neg (lt_of_not_ge hb')] at low high
      right
      rw [abs_of_neg (lt_of_not_ge hb')]
      exact abs_lt.mpr ⟨by omega, by omega⟩
  · by_cases hb' : 0 ≤ b
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_nonneg hb'] at low high
      right
      rw [abs_of_nonneg hb']
      exact abs_lt.mpr ⟨by omega, by omega⟩
    · rw [abs_of_neg (lt_of_not_ge ha), abs_of_neg (lt_of_not_ge hb')] at low high
      left
      rw [abs_of_neg (lt_of_not_ge hb')]
      exact abs_lt.mpr ⟨by omega, by omega⟩

#print axioms no_two
#print axioms nine_norm
#print axioms reduce_abs

end MordellIndependentExamples
