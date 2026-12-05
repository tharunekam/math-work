import Mathlib.Data.Nat.Fib.Basic

namespace A154258.Gaps

/-- Folding an escaping column about a common period halves its upper bound
when the value at index zero cannot be an admissible escape. The two final
hypotheses implement F_1 = F_2 for the original strict index convention. -/
theorem centered_origin_of_nonzero {g period : ℕ} (P : ℕ → ℕ → Prop)
    (hg : 0 < g) (hp : 3*g ≤ period)
    (escape : ∀ b, ∃ s < 6*g, ∃ y, b ≤ y ∧ y < b+6*g ∧ P s y)
    (left : ∀ s z, z ≤ period → P s (period-z) → P s z)
    (right : ∀ s z, P s (period+z) → P s z)
    (nonzero : ∀ s t, P s t → 0 < s ∧ 0 < t)
    (duplicateRow : ∀ t, P 1 t → P 2 t)
    (duplicateCol : ∀ s, P s 1 → P s 2) :
    ∃ s, 1 < s ∧ s < 6*g ∧ ∃ t, 1 < t ∧ t ≤ 3*g ∧ P s t := by
  obtain ⟨x, hx, y, lo, hi, good⟩ := escape (period-3*g)
  have fold : ∃ t, t ≤ 3*g ∧ P x t := by
    by_cases h : y ≤ period
    · refine ⟨period-y, by omega, left x (period-y) (by omega) ?_⟩
      rwa [show period-(period-y) = y by omega]
    · refine ⟨y-period, by omega, right x (y-period) ?_⟩
      rwa [show period+(y-period) = y by omega]
  obtain ⟨t, ht, ok⟩ := fold
  obtain ⟨xp, tp⟩ := nonzero x t ok
  obtain ⟨s, hs, ws, okt⟩ : ∃ s, 1 < s ∧ s < 6*g ∧ P s t := by
    by_cases h : x = 1
    · exact ⟨2, by decide, by omega, duplicateRow t (h ▸ ok)⟩
    · exact ⟨x, by omega, hx, ok⟩
  refine ⟨s, hs, ws, ?_⟩
  by_cases h : t = 1
  · exact ⟨2, by decide, by omega, duplicateCol s (h ▸ okt)⟩
  · exact ⟨t, by omega, ht, okt⟩

/-- The centered column and the forward row give a single Fibonacci bound on
the original sum. -/
theorem centered_shift_bound {g s t : ℕ} (hg : 0 < g) (hs : s < 6*g)
    (ht : t ≤ 3*g) : Nat.fib s + Nat.fib t ^ 2 ≤ Nat.fib (6*g+1) := by
  let m := 3*g-1
  have hsucc : m+1 = 3*g := by dsimp [m]; omega
  have hr : Nat.fib s ≤ Nat.fib (2*m+1) :=
    Nat.fib_mono (by dsimp [m]; omega)
  have hc := Nat.fib_mono ht
  have square : Nat.fib t ^ 2 ≤ Nat.fib (2*m+1) := by
    calc
      Nat.fib t ^ 2 ≤ Nat.fib (3*g) ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul hc hc
      _ = Nat.fib (m+1) ^ 2 := by rw [hsucc]
      _ ≤ Nat.fib (2*m+1) := by rw [Nat.fib_two_mul_add_one]; omega
  have next := Nat.fib_le_fib_succ (n := 2*m+1)
  have sum := Nat.fib_add_two (n := 2*m+1)
  rw [show 2*m+1+2 = 6*g+1 by dsimp [m]; omega] at sum
  omega

end A154258.Gaps

#print axioms A154258.Gaps.centered_origin_of_nonzero
#print axioms A154258.Gaps.centered_shift_bound
