import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Erdos77CrossingBlocks

/-- A monotone numerator forces long consecutive blocks of intermediate normalized
values on every repeated downward crossing. The endpoint inequality controls
the relative length of the block without any bound on upward jumps. -/
theorem recurring_blocks (F : ℕ → ℝ) (inc : Monotone F) (lo hi : ℝ)
    (oftenHigh : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ hi * (n : ℝ) ≤ F n)
    (oftenLow : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ F n ≤ lo * (n : ℝ)) (N : ℕ) :
    ∃ j m : ℕ, N ≤ j ∧ j < m ∧ hi * (j : ℝ) ≤ lo * (m : ℝ) ∧
      ∀ n : ℕ, j < n → n < m → lo * (n : ℝ) < F n ∧ F n < hi * (n : ℝ) := by
  classical
  obtain ⟨a, hNa, highA⟩ := oftenHigh N
  have existsLow : ∃ n : ℕ, a < n ∧ F n ≤ lo * (n : ℝ) := by
    obtain ⟨n, hn, lowN⟩ := oftenLow (a + 1)
    exact ⟨n, hn, lowN⟩
  let m := Nat.find existsLow
  have endLow : a < m ∧ F m ≤ lo * (m : ℝ) := Nat.find_spec existsLow
  let peaks := (Finset.Ico a m).filter (fun n : ℕ => hi * (n : ℝ) ≤ F n)
  have memA : a ∈ peaks := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, endLow.1⟩, highA⟩
  let j := peaks.max' ⟨a, memA⟩
  have memJ : j ∈ peaks := peaks.max'_mem _
  obtain ⟨during, highJ⟩ := Finset.mem_filter.mp memJ
  obtain ⟨haj, hjm⟩ := Finset.mem_Ico.mp during
  refine ⟨j, m, hNa.trans haj, hjm, highJ.trans ((inc hjm.le).trans endLow.2), ?_⟩
  intro n hjn hnm
  have afterA : a < n := lt_of_le_of_lt haj hjn
  constructor
  · exact lt_of_not_ge (fun h => Nat.find_min existsLow hnm ⟨afterA, h⟩)
  · apply lt_of_not_ge
    intro h
    have memN : n ∈ peaks := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨afterA.le, hnm⟩, h⟩
    exact (Nat.not_le.mpr hjn) (peaks.le_max' n memN)

/-- Counting in [0,m) gives a quantitative recurrence statement that is
stronger than the existence of one convergent subsequence. The additive
one comes from the endpoint of the open interval. -/
theorem frequent_occupancy (F : ℕ → ℝ) (inc : Monotone F) (lo hi : ℝ) (hhi : 0 < hi)
    (oftenHigh : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ hi * (n : ℝ) ≤ F n)
    (oftenLow : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ F n ≤ lo * (n : ℝ)) (N : ℕ) :
    ∃ m : ℕ, N < m ∧
      (hi - lo) * (m : ℝ) ≤ hi * ((((Finset.range m).filter
        (fun n : ℕ => lo * (n : ℝ) < F n ∧ F n < hi * (n : ℝ))).card : ℝ) + 1) := by
  classical
  obtain ⟨j, m, hNj, hjm, ratio, block⟩ := recurring_blocks F inc lo hi oftenHigh oftenLow N
  let inside := (Finset.range m).filter (fun n : ℕ => lo * (n : ℝ) < F n ∧ F n < hi * (n : ℝ))
  have incl : Finset.Ioo j m ⊆ inside := by
    intro n hn
    obtain ⟨hjn, hnm⟩ := Finset.mem_Ioo.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnm, block n hjn hnm⟩
  have hc := Finset.card_le_card incl
  rw [Nat.card_Ioo] at hc
  have hn : m ≤ j + inside.card + 1 := by omega
  have hr : (m : ℝ) ≤ (j : ℝ) + (inside.card : ℝ) + 1 := by exact_mod_cast hn
  have scaled := mul_le_mul_of_nonneg_left hr hhi.le
  refine ⟨m, lt_of_le_of_lt hNj hjm, ?_⟩
  change (hi - lo) * (m : ℝ) ≤ hi * ((inside.card : ℝ) + 1)
  linarith only [ratio, scaled]

#print axioms recurring_blocks
#print axioms frequent_occupancy

end Erdos77CrossingBlocks
