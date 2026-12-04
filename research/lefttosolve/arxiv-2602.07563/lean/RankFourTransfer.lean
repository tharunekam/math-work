import RankFourFormula

noncomputable section

namespace WastlundRankFourTransfer

open WastlundRankFourFormula WastlundRankFourRecurrence

/-- Normalized polynomial: the denominator at zero is the published Delta. -/
def normalized (m n z : ℂ) : ℂ := rawNumerator m n z / denominator m n 0

/-- Exact algebraic hypothesis of canonical reduction R1 at rank four. -/
def recurrenceNonzero : Prop :=
  ∀ m n : ℕ, 4 ≤ m → 4 ≤ n →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / 4 →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - 4 + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          ((n - 4 + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - 4 + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L 4 4 ≠ 0

/-- Transfer closed-disk polynomial nonvanishing to R1's open-disk conclusion.
This theorem does not assume a solution of the ghost integral recurrence. -/
theorem transfer (hp : ∀ m n : ℕ, 4 ≤ m → 4 ≤ n → ∀ z : ℂ,
    ‖z‖ ≤ ((m : ℝ)*n)/4 → normalized m n z ≠ 0) : recurrenceNonzero := by
  intro m n hm hn z hz L h00 hoff hdiag hzero
  have hN := forwardNumerator_eq m n hm hn z L h00 hoff hdiag
  rw [numerator_identity, hzero, mul_zero] at hN
  have h1 : (n : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have h2 : (n : ℂ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 2 by omega))
  have h3 : (n : ℂ) - 3 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 3 by omega))
  have h0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hh : horizon (n : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2) h1) h0
  have hnraw : rawNumerator (m:ℂ) (n:ℂ) z = 0 :=
    (mul_eq_zero.mp hN.symm).resolve_left hh
  exact hp m n hm hn z hz.le (by simp [normalized, hnraw])

end WastlundRankFourTransfer
