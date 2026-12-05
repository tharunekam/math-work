import Init

namespace MO515077.TranslationExtrema

/-- A sphere sequence which is the sum of two consecutive crossing counts
inherits a peak from their unimodality. -/
theorem unimodal_of_adjacent_sums (h a : Nat → Nat) (k : Nat)
    (first : h 0 ≤ h 1)
    (split : ∀ d, h (d + 1) = a d + a (d + 1))
    (inc : ∀ d < k, a d ≤ a (d + 1))
    (dec : ∀ d ≥ k, a (d + 1) ≤ a d) :
    ∃ peak : Nat, (∀ d < peak, h d ≤ h (d + 1)) ∧
      (∀ d ≥ peak, h (d + 1) ≤ h d) := by
  have before (d : Nat) (hd : d < k) : h d ≤ h (d + 1) := by
    cases d with
    | zero => exact first
    | succ j =>
      have h₁ := inc j (by omega)
      have h₂ := inc (j + 1) (by omega)
      have h₃ := split j
      have h₄ := split (j + 1)
      omega
  have after (d : Nat) (hd : k < d) : h (d + 1) ≤ h d := by
    cases d with
    | zero => omega
    | succ j =>
      have h₁ := dec j (by omega)
      have h₂ := dec (j + 1) (by omega)
      have h₃ := split j
      have h₄ := split (j + 1)
      omega
  by_cases peakStep : h k ≤ h (k + 1)
  · refine ⟨k + 1, ?_, ?_⟩
    · intro d hd
      by_cases eq : d = k
      · simpa [eq] using peakStep
      · exact before d (by omega)
    · intro d hd
      exact after d (by omega)
  · refine ⟨k, before, ?_⟩
    intro d hd
    by_cases eq : d = k
    · subst d
      omega
    · exact after d (by omega)

/-- Horizontal translation edges contribute one first difference to the
two-level extremum comparison, including for odd moduli. -/
theorem layer_change (h a flat extrema : Nat → Int)
    (split : ∀ d, h (d + 1) = a d + a (d + 1) + flat (d + 1))
    (net : ∀ d, a (d + 1) - a d = extrema (d + 1)) (j : Nat) :
    h (j + 2) - h (j + 1) =
      extrema (j + 1) + extrema (j + 2) + flat (j + 2) - flat (j + 1) := by
  change h (j + 1 + 1) - h (j + 1) =
    extrema (j + 1) + extrema (j + 1 + 1) + flat (j + 1 + 1) - flat (j + 1)
  have s₁ := split j
  have s₂ := split (j + 1)
  have e₁ := net j
  have e₂ := net (j + 1)
  omega

#print axioms unimodal_of_adjacent_sums
#print axioms layer_change

end MO515077.TranslationExtrema
