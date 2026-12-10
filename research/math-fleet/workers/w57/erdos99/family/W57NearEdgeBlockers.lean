import Mathlib

/-!
Scalar interfaces for NEAR-EDGE-BLOCKER-EXPANSION.md.
These do not construct the Euclidean candidate apices, prove the planar packing
bounds, or establish the unrestricted Erdos 99 statement.
-/

namespace W57.NearEdgeBlockers

/-- An opposite-side point cannot block the unit-circle intersection while
remaining one-separated from both endpoints. The coordinate conditions
use the horizontal base with endpoints at -d/2 and d/2. -/
theorem opposite_side_impossible (d h x y : ℝ)
    (hd : 0 ≤ d) (hdmax : d ≤ 21 / 20)
    (hh : 0 ≤ h) (hy : y ≤ 0)
    (hcircle : h ^ 2 + (d / 2) ^ 2 = 1)
    (hblock : x ^ 2 + (y - h) ^ 2 < 1)
    (hp : 1 ≤ (x + d / 2) ^ 2 + y ^ 2)
    (hq : 1 ≤ (x - d / 2) ^ 2 + y ^ 2) : False := by
  have hhy : h * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh hy
  have hs : x ^ 2 + y ^ 2 < (d / 2) ^ 2 := by
    nlinarith only [hblock, hcircle, hhy]
  have hprod : 0 ≤ (21 / 20 - d) * (21 / 20 + d) :=
    mul_nonneg (sub_nonneg.mpr hdmax) (by linarith)
  have hd2 : d ^ 2 < 2 := by
    nlinarith only [hprod]
  nlinarith only [hp, hq, hs, hd2]

/-- Integer disjoint-pair count from the strict annular area bound. -/
theorem annular_pair_count (k : ℕ) (h : 2 * k < 24) : k ≤ 11 := by
  omega

/-- The radius-based strict area bound used in greedy trial selection. -/
theorem trial_area_constant :
    4 * (151 / 40 : ℝ) ^ 2 < 58 := by
  norm_num

theorem trial_conflict_count (k : ℕ) (h : 2 * k < 58) : k ≤ 28 := by
  omega

/-- If the extra deletions and the replacements fail to recover n sites,
the retained blocker population satisfies the Hall-type lower bound. -/
theorem blocker_hall (n c k b : ℕ)
    (hdeleted : c + 2 * k + b ≤ n)
    (hopt : n - (c + 2 * k + b) + 3 * k < n) :
    k + 1 ≤ b + c := by
  omega

/-- A common exceptional blocker set must grow linearly with the family. -/
theorem blocker_expansion (f j b z c : ℕ)
    (hcover : f ≤ 28 * j)
    (hblock : j + 1 ≤ b + c)
    (hz : b ≤ z) :
    f + 28 ≤ 28 * (z + c) := by
  omega

/-- Combine removed-cover, boundary, and eligible-apex exceptions. -/
theorem two_sided_budget (t good c boundary eligible : ℕ)
    (hcount : t ≤ good + c + boundary + eligible)
    (hcap : eligible + 11 ≤ 11 * c) :
    t + 11 ≤ good + 12 * c + boundary := by
  omega

end W57.NearEdgeBlockers
