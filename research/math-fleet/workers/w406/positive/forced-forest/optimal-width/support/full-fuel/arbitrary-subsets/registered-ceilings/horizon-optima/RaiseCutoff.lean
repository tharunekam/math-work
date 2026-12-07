import MathFleet.W406.NecessaryCutoff

/-! A price row remains feasible when its cutoff rises within its horizon or below the special congruence modulus.
The relation `Bounds` and the candidate formulas are TheBarLab's recurrence. -/
open Finset
namespace MathFleet.W406.ForcedForest
open MathFleet.W114

theorem raiseCutoff {b c D z z' H e : ℕ} {X : Finset ℕ}
    {cost : ℕ → ℚ} {rate : ℚ} (row : Bounds b c D X z H e cost rate)
    (increase : z ≤ z')
    (within : z' ≤ H+1 ∨ (2 ≤ min (b+1) z' ∧ z' ≤ 2097152 ∧ H < 2097152)) : Bounds b c D X z' H e cost rate := by
  obtain ⟨he,hH,hD,hr,hc,hm,hs,hp,budget⟩ := row
  refine ⟨he,hH,hD,hr,hc,?_,?_,?_,?_⟩
  · intro k
    have old := hm k
    dsimp only at old ⊢
    rcases old with below | alternative
    · exact Or.inl (lt_of_lt_of_le below increase)
    · exact Or.inr alternative
  · intro j U member
    dsimp only
    intro hj low high congruence
    rcases within with original | ⟨lower,cutBound,horizonBound⟩
    · exact hs j U member hj ((min_le_min_left (b+1) increase).trans low)
        (high.trans (show max (z'-1) H ≤ max (z-1) H by omega)) congruence
    · have below : candidate 1 j.val U < 2097152 := by omega
      rw [Nat.mod_eq_of_lt below] at congruence
      omega
  · intro k j U member
    dsimp only
    intro hk low
    exact hp k j U member hk (increase.trans low)
  · have order : max 2097153 (min H (6*z-1)) ≤ max 2097153 (min H (6*z'-1)) :=
      max_le_max_left _ (min_le_min_left _ (by omega))
    have positive : (0:ℚ) < (max 2097153 (min H (6*z-1)) : ℕ) := by
      exact_mod_cast (show 0 < max 2097153 (min H (6*z-1)) from
        lt_of_lt_of_le (by decide : 0 < 2097153) (le_max_left _ _))
    have base : (1:ℚ)/(max 2097153 (min H (6*z'-1)) : ℕ) ≤
        1/(max 2097153 (min H (6*z-1)) : ℕ) :=
      div_le_div_of_nonneg_left (by norm_num) positive (Nat.cast_le.mpr order)
    linarith only [budget,base]

end MathFleet.W406.ForcedForest
