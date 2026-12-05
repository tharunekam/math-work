import CrossingBlocks
import RamseyDrift
import Mathlib.Topology.Order.LiminfLimsup

open Filter
open Erdos77RamseyDrift

namespace Erdos77RamseyOccupancy

/-- Clamping the single possible zero value supplies a monotone logarithm
at every natural index. The positive-index normalized sequence is unchanged. -/
noncomputable def numerator (n : ℕ) : ℝ :=
  Real.log (max 1 (SimpleGraph.diagonalRamsey n : ℝ))

theorem numerator_monotone : Monotone numerator := by
  intro m n hmn
  have h : (SimpleGraph.diagonalRamsey m : ℝ) ≤ SimpleGraph.diagonalRamsey n := by
    exact_mod_cast diagonalRamsey_monotone hmn
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le_max_left _ h)

theorem normalized_eq (n : ℕ) : normalizedLog n = numerator n / (n : ℝ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [normalizedLog]
  have h : 1 ≤ SimpleGraph.diagonalRamsey n :=
    (Nat.succ_le_of_lt hn).trans (Erdos77Bounds.le_diagonalRamsey n)
  have h' : (1 : ℝ) ≤ SimpleGraph.diagonalRamsey n := by exact_mod_cast h
  rw [normalizedLog, numerator, max_eq_right h']

/-- At arbitrarily large endpoints m, the actual Ramsey log-growth rate
spends at least m(1-lo/hi)-1 indices strictly between two levels that
lie inside its lower and upper limiting rates. -/
theorem frequent_occupancy_between_limits (lo hi : ℝ) (hhi : 0 < hi)
    (hlo : liminf normalizedLog atTop < lo) (hup : hi < limsup normalizedLog atTop)
    (N : ℕ) :
    ∃ m : ℕ, N < m ∧ (hi - lo) * (m : ℝ) ≤ hi *
      ((((Finset.range m).filter (fun n : ℕ => lo < normalizedLog n ∧ normalizedLog n < hi)).card : ℝ) + 1) := by
  classical
  have lower : IsBoundedUnder (· ≥ ·) atTop normalizedLog :=
    isBoundedUnder_of ⟨0, normalizedLog_nonneg⟩
  have upper : IsBoundedUnder (· ≤ ·) atTop normalizedLog :=
    isBoundedUnder_of ⟨Real.log 4, normalizedLog_le_log_four⟩
  have highs : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ hi * (n : ℝ) ≤ numerator n := by
    intro K
    obtain ⟨n, hKn, h⟩ := (frequently_atTop.1
      (frequently_lt_of_lt_limsup (IsBounded.isCobounded_le lower) hup)) (max K 1)
    have hn : 0 < n := (le_max_right K 1).trans hKn
    rw [normalized_eq n] at h
    exact ⟨n, (le_max_left K 1).trans hKn, ((lt_div_iff₀ (by exact_mod_cast hn)).mp h).le⟩
  have lows : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ numerator n ≤ lo * (n : ℝ) := by
    intro K
    obtain ⟨n, hKn, h⟩ := (frequently_atTop.1
      (frequently_lt_of_liminf_lt (IsBounded.isCobounded_ge upper) hlo)) (max K 1)
    have hn : 0 < n := (le_max_right K 1).trans hKn
    rw [normalized_eq n] at h
    exact ⟨n, (le_max_left K 1).trans hKn, ((div_lt_iff₀ (by exact_mod_cast hn)).mp h).le⟩
  obtain ⟨m, hNm, bound⟩ := Erdos77CrossingBlocks.frequent_occupancy
    numerator numerator_monotone lo hi hhi highs lows N
  refine ⟨m, hNm, bound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hhi.le
  rw [add_le_add_iff_right]
  exact_mod_cast (Finset.card_le_card (s := (Finset.range m).filter
    (fun n : ℕ => lo * (n : ℝ) < numerator n ∧ numerator n < hi * (n : ℝ)))
    (t := (Finset.range m).filter (fun n : ℕ => lo < normalizedLog n ∧ normalizedLog n < hi))
    (by
      intro n hn
      obtain ⟨before, h₁, h₂⟩ := Finset.mem_filter.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨before, ?_⟩
      rcases n.eq_zero_or_pos with rfl | hp
      · simp only [Nat.cast_zero, mul_zero] at h₁ h₂
        exact (lt_asymm h₁ h₂).elim
      · have hp' : (0 : ℝ) < n := by exact_mod_cast hp
        rw [normalized_eq n]
        exact ⟨(lt_div_iff₀ hp').mpr h₁, (div_lt_iff₀ hp').mpr h₂⟩))

#print axioms numerator_monotone
#print axioms normalized_eq
#print axioms frequent_occupancy_between_limits

end Erdos77RamseyOccupancy
