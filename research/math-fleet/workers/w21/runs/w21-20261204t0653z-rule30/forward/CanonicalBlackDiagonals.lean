import W21Rule30.CanonicalPhaseWords
import W21Rule30.DiagonalResetClock
import W21Rule30.LagTwoWesternHamming

/-!
Unbounded black diagonals are a prior result of the Rule 30 Prize Kit
(Rule30LeftUnbounded.D_infinitely_many_black). This independent
canonical assembly uses that result's reset/period argument, the
backward finite-word obstruction and the actual singleton edge.
-/
namespace MathFleetW21Rule30.LeftDiagonal

private theorem double_same_period {f : ℕ → Bool} {P : ℕ}
    (h : HasTailPeriod f P) : HasTailPeriod f (2*P) := by
  obtain ⟨N, hn⟩ := h
  refine ⟨N, ?_⟩
  intro t ht
  rw [show t + 2*P = (t+P)+P by omega]
  exact (hn (t+P) (by omega)).trans (hn t ht)

private theorem finite_diagonal_period (m : ℕ) :
    ∃ P : ℕ, 0 < P ∧ ∀ j ≤ m+1, HasTailPeriod (D j) P := by
  induction m with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro j hj
    have hc : j = 0 ∨ j = 1 := by omega
    rcases hc with rfl | rfl
    · exact D_zero_period 1
    · exact D_one_period 1
  | succ m ih =>
    obtain ⟨P, hp, old⟩ := ih
    refine ⟨2*P, by omega, ?_⟩
    intro j hj
    by_cases he : j ≤ m+1
    · exact double_same_period (old j he)
    · have hlast : j = m+2 := by omega
      subst j
      exact tail_period_double (D m) (D (m+1)) (D (m+2)) P (D_step m)
        (old m (by omega)) (old (m+1) (by omega))

/-- Canonical singleton version of the established black-diagonal abundance. -/
theorem canonical_unbounded_black_diagonals (K : ℕ) :
    ∃ j ≥ K, ∃ N : ℕ, ∀ t ≥ N, Rule30.state t ((j : ℤ) - (t : ℤ)) = true := by
  by_contra no
  have notWhite (j : ℕ) (hj : K ≤ j) : ¬ HasTailValue (D j) false := by
    intro white
    exact no ⟨j+2, by omega, black_two_after_white j white⟩
  obtain ⟨P, pos, initial⟩ := finite_diagonal_period K
  have all : ∀ j : ℕ, HasTailPeriod (D j) P := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases early : j ≤ K+1
      · exact initial j early
      · obtain ⟨i, rfl⟩ : ∃ i, j = i+2 := ⟨j-2, by omega⟩
        exact tail_period_of_black_reset (D i) (D (i+1)) (D (i+2)) P (D_step i)
          (ih i (by omega)) (ih (i+1) (by omega)) (notWhite (i+1) (by omega))
  let d (j : ℤ) (t : ℕ) := Rule30.state t (j - (t : ℤ))
  have west (j : ℤ) (hj : j < 0) (t : ℕ) : d j t = false :=
    state_eq_false_of_lt_neg_time t _ (by omega)
  apply no_common_period_for_left_edge d P pos west
  · intro t
    exact D_zero_black t
  · intro j t
    dsimp only [d]
    rw [Rule30.state_succ]
    simp only [Rule30.step, Nat.cast_add, Nat.cast_one]
    rw [show j - ((t : ℤ)+1) - 1 = (j-2) - (t : ℤ) by ring,
        show j - ((t : ℤ)+1) + 1 = j - (t : ℤ) by ring,
        show j - ((t : ℤ)+1) = (j-1) - (t : ℤ) by ring]
  · intro j
    by_cases hj : j < 0
    · exact ⟨0, fun t _ => (west j hj (t+P)).trans (west j hj t).symm⟩
    · have hj' : 0 ≤ j := by omega
      simpa only [d, D, HasTailPeriod, Int.toNat_of_nonneg hj'] using all j.toNat

/-- For every M, all sufficiently late pairs of actual singleton rows two
ticks apart have M distinct strictly western white-to-black changes. -/
theorem canonical_lag_two_western_hamming (M : ℕ) :
    ∃ N : ℕ, ∀ t ≥ N, ∃ sites : Finset ℤ, sites.card = M ∧
      ∀ p ∈ sites, p < 0 ∧ Rule30.state t p = false ∧
        Rule30.state (t+2) p = true :=
  lag_two_western_hamming_of_unbounded_black_diagonals canonical_unbounded_black_diagonals M

end MathFleetW21Rule30.LeftDiagonal
