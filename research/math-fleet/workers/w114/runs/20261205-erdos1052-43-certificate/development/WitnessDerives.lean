import MathFleet.W114.OneStep

/-! An induction on fuel converts a canonical witness into a finite derivation. -/

namespace MathFleet.W114

/-- A witness for the canonical rule yields a finite derivation at each of its states. -/
theorem hasWitness_derives {l b c D : ℕ} {X : Finset ℕ}
    (h : HasWitness l b c D X) : Derives l b c D X := by
  obtain ⟨W, root, zero, step⟩ := h
  suffices all : ∀ l b c D X, W l b c D X → Derives l b c D X from all _ _ _ _ _ root
  intro l
  induction l with
  | zero =>
    intro b c D X hw
    exact (zero b c D X hw).elim
  | succ l ih =>
    intro b c D X hw
    rcases step l b c D X hw with ht | ⟨z, H, e, cost, rate, he, hH, hD, hr, hc, hm, hx, hq, hbudget, edges⟩
    · exact Or.inl ht
    · refine Or.inr ⟨z, H, e, cost, rate, ⟨he, hH, hD, hr, hc, hm, hx, hq, hbudget⟩, ?_⟩
      intro k j U hU
      dsimp only
      intro hk hb hz hp hbad
      exact ih _ _ _ _ (edges k j U hU hk hb hz hp hbad)

end MathFleet.W114
