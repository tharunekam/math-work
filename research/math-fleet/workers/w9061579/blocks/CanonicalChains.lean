import ChainClassification
import OMAStatements.S_oeis_a087597

namespace A087597.CanonicalChains

open A087597.ChainClassification OMA.S_oeis_a087597

private theorem triangular_iff (z : Nat) : IsTriangular z ↔ triangular z := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk.symm⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, hk.symm⟩

/-- All three numbers and all three digit differences satisfy the exact catalog definitions. -/
theorem canonical_two_extensions (z : Nat) :
    (0 < z / 100 ∧ z / 100 ∈ a087597Set ∧ z / 10 ∈ a087597Set ∧ z ∈ a087597Set) ↔
    z = 105 ∨ z = 666 := by
  constructor
  · intro h
    obtain ⟨pos, parent₁, parent₂, terminal⟩ := h
    have tr₁ := (triangular_iff _).mp parent₁.1
    have tr₂ := (triangular_iff _).mp parent₂.1
    have tr₃ := (triangular_iff _).mp terminal.1
    rcases triangular_chain_candidates pos tr₁ tr₂ tr₃ with h | h | h
    · exact Or.inl h
    · subst z
      have image : a040115 153 = 42 := by decide
      have tr := (triangular_iff _).mp terminal.2
      rw [image] at tr
      exact False.elim (forty_two_not_triangular tr)
    · exact Or.inr h
  · intro h
    rcases h with h | h
    · subst z
      exact ⟨by decide, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨14, by decide⟩, ⟨5, by decide⟩⟩⟩
    · subst z
      exact ⟨by decide, ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨11, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨36, by decide⟩, ⟨0, by decide⟩⟩⟩

#print axioms canonical_two_extensions
end A087597.CanonicalChains
