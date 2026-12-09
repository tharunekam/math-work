import Mathlib

/-!
# Scalar interfaces for the quadratic stress matching budget

Candidate arithmetic interfaces, not compiled. Geometric label injection,
finite equilibrium cancellation, the partition and global neighbor bound are
separate obligations in GLOBAL-NEAR-PHASE-QUADRATIC-MATCHING.md.
-/

namespace W57.QuadraticMatchingBudget

theorem full_partition_count (m h hits incomplete full : ℕ)
    (hinc : m ≤ 3 * hits)
    (hsplit : hits = incomplete + full)
    (hmiss : incomplete ≤ h) :
    m ≤ 3 * (full + h) := by
  omega

theorem fine_matching_budget (m h full coarse t : ℕ) (G δ : ℝ)
    (hcount : m ≤ 3 * (full + h))
    (hcover : full ≤ t + coarse)
    (henergy : (coarse : ℝ) * δ ≤ G)
    (hδ : 0 < δ) :
    (m : ℝ) / 3 ≤ (t : ℝ) + (h : ℝ) + G / δ := by
  have hc : (m : ℝ) ≤ 3 * ((full : ℝ) + (h : ℝ)) := by
    exact_mod_cast hcount
  have hf : (full : ℝ) ≤ (t : ℝ) + (coarse : ℝ) := by
    exact_mod_cast hcover
  have hg : (coarse : ℝ) ≤ G / δ := (le_div_iff₀ hδ).2 henergy
  linarith

theorem quarter_matching (m h t : ℕ) (G δ : ℝ)
    (hbudget : (m : ℝ) / 3 ≤ (t : ℝ) + (h : ℝ) + G / δ)
    (hgap : G / δ ≤ (m : ℝ) / 12) :
    (m : ℝ) / 4 ≤ (t : ℝ) + (h : ℝ) := by
  linarith

theorem rational_gap_lower (g Q : ℝ) (q k : ℕ)
    (hk : 1 ≤ k)
    (hQ : (q : ℝ) ≤ Q)
    (hg : 0 ≤ g)
    (he : (q : ℝ) * g = (k : ℝ)) :
    1 ≤ Q * g := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm := mul_le_mul_of_nonneg_right hQ hg
  linarith

theorem denominator_budget_contradiction (m h full : ℕ) (G Q : ℝ)
    (hcount : m ≤ 3 * (full + h))
    (henergy : (full : ℝ) ≤ Q * G)
    (hstrict : Q * G < (m : ℝ) / 3 - (h : ℝ)) :
    False := by
  have hc : (m : ℝ) ≤ 3 * ((full : ℝ) + (h : ℝ)) := by
    exact_mod_cast hcount
  linarith

end W57.QuadraticMatchingBudget
