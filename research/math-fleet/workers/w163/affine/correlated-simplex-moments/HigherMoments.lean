import Mathlib

namespace W163.CorrelatedSimplexMoments

open scoped BigOperators

-- Abstract product of per-simplex separators is a simultaneous separator.
theorem productProbe {K P I : Type*} [CommMonoidWithZero K] [Fintype I]
    (f : I → P → K) (p : P) (S : Set P)
    (hone : ∀ i, f i p = 1)
    (hzero : ∀ q ∈ S, q ≠ p → ∃ i, f i q = 0) :
    (∏ i, f i p) = 1 ∧
      ∀ q ∈ S, q ≠ p → (∏ i, f i q) = 0 := by
  classical
  constructor
  · simp [hone]
  · intro q hq hqp
    obtain ⟨i, hi⟩ := hzero q hq hqp
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi

-- One shared plane bit fixes exactly one choice of the second color.
theorem uniqueSharedColor (p q c : Bool) :
    ∃! d : Bool, (c ^^ p) = (d ^^ q) := by
  cases p <;> cases q <;> cases c <;> decide

theorem triangleEndpoint {V : Type*} (a b c x y : V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : x=a ∨ x=b ∨ y=a ∨ y=b)
    (h₂ : x=a ∨ x=c ∨ y=a ∨ y=c)
    (h₃ : x=b ∨ x=c ∨ y=b ∨ y=c) :
    x=a ∨ x=b ∨ x=c := by
  classical
  by_cases hxa : x=a
  · exact Or.inl hxa
  by_cases hxb : x=b
  · exact Or.inr (Or.inl hxb)
  by_cases hxc : x=c
  · exact Or.inr (Or.inr hxc)
  simp only [hxa, hxb, hxc, false_or] at h₁ h₂ h₃
  rcases h₁ with hy | hy
  · subst y
    rcases h₃ with h | h
    · exact (hab h).elim
    · exact (hac h).elim
  · subst y
    rcases h₂ with h | h
    · exact (hab h.symm).elim
    · exact (hbc h).elim

theorem componentBudget (s : ℕ) (hs : 4 ≤ s) :
    3*s ≤ 2*(2*(s-1)) := by omega

theorem pairTripleBudget :
    3*2 ≤ 2*3 ∧ 3*3 ≤ 2*(2+3) := by decide

#print axioms productProbe
#print axioms uniqueSharedColor
#print axioms triangleEndpoint
#print axioms componentBudget
#print axioms pairTripleBudget

end W163.CorrelatedSimplexMoments
