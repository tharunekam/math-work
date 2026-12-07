import Window

namespace E138Regularity

/-- Nested affine restrictions accumulate their density gains. The schedule
bounds the length available before each use of the one-step theorem. -/
theorem uniform_window_of_steps
    {N T : ℕ} {θ : ℝ} {lengths : ℕ → ℕ}
    {good : (ℕ → Fin 2) → ℕ → Prop} (χ : ℕ → Fin 2)
    (start : lengths 0 ≤ N) (cutoff : 1 < (T : ℝ) * θ)
    (advance : ∀ i < T, ∀ (M : ℕ), lengths i ≤ M → ∀ ψ : ℕ → Fin 2,
      good ψ M ∨ ∃ V : Window M, lengths (i+1) ≤ V.len ∧
        density ψ M + θ ≤ density (V.colour ψ) V.len) :
    ∃ W : Window N, good (W.colour χ) W.len := by
  classical
  by_contra missing
  have bad (W : Window N) : ¬ good (W.colour χ) W.len :=
    fun hg => missing ⟨W,hg⟩
  have build (i : ℕ) (hi : i ≤ T) :
      ∃ W : Window N, lengths i ≤ W.len ∧ (i : ℝ) * θ ≤ density (W.colour χ) W.len := by
    induction i with
    | zero =>
      refine ⟨Window.full N, start, ?_⟩
      simpa only [Nat.cast_zero, zero_mul] using density_nonneg ((Window.full N).colour χ) (Window.full N).len
    | succ i ih =>
      obtain ⟨W,hw,hd⟩ := ih (by omega)
      obtain hg | ⟨V,hv,hδ⟩ := advance i (by omega) W.len hw (W.colour χ)
      · exact (bad W hg).elim
      · refine ⟨W.restrict V,hv,?_⟩
        rw [Window.restrict_colour]
        change ((i+1 : ℕ) : ℝ) * θ ≤ density (V.colour (W.colour χ)) V.len
        push_cast
        linarith
  obtain ⟨W,_,hW⟩ := build T le_rfl
  exact (not_lt_of_ge (hW.trans (density_le_one _ _))) cutoff

end E138Regularity
