import Mathlib

namespace W13OddFullCensus

-- Zero-indexed real shifts. A hit at zero moves out of the window.
def moveLeft (a : ℕ → ℕ) (j i : ℕ) : ℕ :=
  if i = j then a i - 1 else if i + 1 = j then a i + 1 else a i

theorem moveLeft_iff (a c : ℕ → ℕ) (j : ℕ) (ha : 0 < a j) :
    (∀ i, moveLeft a j i ≤ c i) ↔
      a j ≤ c j + 1 ∧
      (∀ i, i ≠ j → a i ≤ c i) ∧
      (∀ i, i + 1 = j → a i < c i) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hj := h j
      simp [moveLeft] at hj
      omega
    · intro i hij
      have hi := h i
      unfold moveLeft at hi
      rw [if_neg hij] at hi
      split at hi <;> omega
    · intro i hp
      have hij : i ≠ j := by omega
      have hi := h i
      simpa [moveLeft, hij, hp, Nat.add_one_le_iff] using hi
  · rintro ⟨hj, hrest, hp⟩ i
    by_cases hij : i = j
    · subst i
      simp [moveLeft]
      omega
    · unfold moveLeft
      rw [if_neg hij]
      split
      · rename_i hprev
        have hh := hp i hprev
        omega
      · exact hrest i hij

-- If the original profile fails, one move can succeed only at a unique
-- overloaded coordinate, with exactly one unit of excess and predecessor slack.
theorem failed_profile_repair_iff (a c : ℕ → ℕ) (j : ℕ)
    (hfail : ∃ i, c i < a i) :
    (0 < a j ∧ ∀ i, moveLeft a j i ≤ c i) ↔
      a j = c j + 1 ∧ (∀ i, i ≠ j → a i ≤ c i) ∧
      (∀ i, i + 1 = j → a i < c i) := by
  constructor
  · rintro ⟨ha, hm⟩
    obtain ⟨hj, hr, hp⟩ := (moveLeft_iff a c j ha).mp hm
    obtain ⟨i, hi⟩ := hfail
    have he : i = j := by
      by_contra hne
      have hle := hr i hne
      omega
    subst i
    exact ⟨by omega, hr, hp⟩
  · rintro ⟨he, hr, hp⟩
    have ha : 0 < a j := by omega
    exact ⟨ha, (moveLeft_iff a c j ha).mpr ⟨by omega, hr, hp⟩⟩

#print axioms moveLeft_iff
#print axioms failed_profile_repair_iff
end W13OddFullCensus
