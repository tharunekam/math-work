import ForcedZeroMatching

open scoped BigOperators

namespace ForcedZeroMatching

/-- The two descriptions of possible costs agree for every choice of sizes,
including sizes for which no matching exists. -/
theorem minimum_eq_registeredCost {m n : ℕ} (k : ℕ) (a : Fin m → Fin n → ℝ) :
    minimum k a = sInf {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
      v = ∑ i, a (row i) (col i)} := by
  unfold minimum
  apply congrArg (fun s : Set ℝ => sInf s)
  apply Set.ext
  intro v
  constructor
  · rintro ⟨⟨row, col⟩, h⟩
    exact ⟨row, col, h.symm⟩
  · rintro ⟨row, col, h⟩
    exact ⟨(row, col), h.symm⟩

/-- The sharp upper bound for the cost expression in Wästlund's registered
statement. -/
theorem registeredCost_le_forcedZero {k m n : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m)
    (a : Fin m → Fin n → ℝ) (ha : ∀ i j, 0 ≤ a i j)
    (hz : a ⟨0, by omega⟩ ⟨0, by omega⟩ = 0) :
    sInf {v | ∃ (row : Fin k ↪ Fin m) (col : Fin k ↪ Fin n),
      v = ∑ i, a (row i) (col i)} ≤
    (((k : ℝ) - 1) / ((m : ℝ) * ((n : ℝ) - 1))) *
      (∑ i, ∑ j, a i j) := by
  rw [← minimum_eq_registeredCost k a]
  exact minimum_le_forcedZero hk hkn hnm a ha hz

end ForcedZeroMatching
