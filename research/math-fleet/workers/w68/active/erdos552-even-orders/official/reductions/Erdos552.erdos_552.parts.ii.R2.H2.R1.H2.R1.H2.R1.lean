import OMAReductions.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1
import Mathlib

/-!
# The bipartite Moore bound in the regular-order obstruction

Count the distinct length-two paths within each colour class. At high
degrees their two lower bounds put every bipartite candidate beyond the
upper endpoint of the band. The remaining hypothesis concerns graphs that
admit no proper two-colouring.

Lean formalization by @tharunekam.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph

/-- A positive-degree bipartite regular graph without a four-cycle has
at least two copies of the one-sided two-step bound. -/
def H1 : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∀ v, G.degree v = k) → ¬ (cycleGraph 4).IsContained G →
    (∃ col : Fin n → Bool, ∀ {v w}, G.Adj v w → col v ≠ col w) →
    2 * (k * (k - 1) + 1) ≤ n

/-- Find a forbidden order for regular graphs that admit no proper
two-colouring. -/
def H2 : Prop :=
  ∀ c K : ℕ, ∃ k : ℕ, K ≤ k ∧ k % 2 = 0 ∧ ∃ n : ℕ,
    (k + c + 1) ^ 2 ≤ n ∧ n < (k + c + 3) ^ 2 ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v = k) →
      (¬ ∃ col : Fin n → Bool, ∀ {v w}, G.Adj v w → col v ≠ col w) →
      (cycleGraph 4).IsContained G

theorem below_moore {n k c : ℕ} (large : 4 * (c + 3) + 4 ≤ k)
    (upper : n < (k + c + 3) ^ 2) : n < 2 * (k * (k - 1) + 1) := by
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le large
  have hpred : k - 1 = 4 * (c + 3) + 3 + u := by omega
  rw [hpred, hu]
  rw [hu] at upper
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1.H2 := by
  intro moore obstruction c K
  obtain ⟨k, hk, even, n, lo, hi, force⟩ := obstruction c (max K (4 * (c + 3) + 4))
  have large : 4 * (c + 3) + 4 ≤ k := (Nat.le_max_right _ _).trans hk
  refine ⟨k, (Nat.le_max_left _ _).trans hk, even, n, lo, hi, ?_⟩
  intro G _ regular
  by_cases colour : ∃ col : Fin n → Bool, ∀ {v w}, G.Adj v w → col v ≠ col w
  · by_contra free
    have bound := moore n k (by nlinarith) (by omega) G regular free colour
    exact (Nat.not_lt_of_ge bound) (below_moore large hi)
  · exact force G regular colour

end OMA.R_Erdos552_erdos_552_parts_ii_R2_H2_R1_H2_R1_H2_R1
