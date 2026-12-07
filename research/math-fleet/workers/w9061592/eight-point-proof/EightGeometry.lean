import Mathlib

namespace EightPentagon

/-- A quadruple condition on two chords sharing a middle vertex makes the
orientation independent of both choices of endpoint. -/
theorem chord_consistency {P : Type*} [LinearOrder P] (o : P → P → P → Bool)
    (S : Finset P)
    (hquad : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      o a b c = o a b d ∧ o a c d = o b c d) :
    ∀ j ∈ S, ¬ ((∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
      (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true)) := by
  intro j hj
  rintro ⟨⟨i, hi, k, hk, hij, hjk, hfalse⟩, a, ha, c, hc, haj, hjc, htrue⟩
  have hl : o i j k = o a j k := by
    rcases lt_trichotomy i a with hx | hx | hx
    · exact (hquad i hi a ha j hj k hk hx haj hjk).2
    · rw [hx]
    · exact (hquad a ha i hi j hj k hk hx hij hjk).2.symm
  have hr : o a j k = o a j c := by
    rcases lt_trichotomy k c with hx | hx | hx
    · exact (hquad a ha j hj k hk c hc haj hjk hx).1
    · rw [hx]
    · exact (hquad a ha j hj c hc k hk haj hjc hx).1.symm
  exact Bool.noConfusion (hfalse.symm.trans (hl.trans (hr.trans htrue)))

/-- A cap-free configuration has a positive orientation on at least one
of the four triangular faces of each quadrilateral. -/
theorem positive_face {P : Type*} [LinearOrder P] (o : P → P → P → Bool)
    (hcap : ¬ ∃ D : Finset P, D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → o i j k = false)
    {a b c d : P} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    o a b c = true ∨ o a b d = true ∨ o a c d = true ∨ o b c d = true := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  apply hcap
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · simp [ne_of_lt hab, ne_of_lt hbc, ne_of_lt hcd,
      ne_of_lt (hab.trans hbc), ne_of_lt (hbc.trans hcd),
      ne_of_lt (hab.trans (hbc.trans hcd))]
  · intro i hi j hj k hk hij hjk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
    grind

end EightPentagon
