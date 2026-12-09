import FormalConjectures.ErdosProblems.«99»
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The projection argument for the exterior of a connected plane drawing.
An edge may be visible from both directions. Each visibility uses one of its
two sides, independently of the number of distinct faces touching the edge. -/

open Set MeasureTheory
open scoped BigOperators

namespace W57.OuterDiameter

/-- Unit intervals covering an open interval apart from finitely many exceptional
coordinates must number at least its length. Applied separately to upper and
lower visible edges, this retains the two exterior sides of each visible bridge. -/
theorem width_le_card_of_cover {E : Type*} (edges : Finset E) (lo hi : E → ℝ)
    (exceptions : Finset ℝ) (a b : ℝ)
    (hspan : ∀ e ∈ edges, hi e - lo e ≤ 1)
    (hcover : Ioo a b ⊆ (exceptions : Set ℝ) ∪ ⋃ e ∈ edges, Icc (lo e) (hi e)) :
    b - a ≤ edges.card := by
  have hzero : volume (exceptions : Set ℝ) = 0 := exceptions.finite_toSet.measure_zero _
  have hvol : ENNReal.ofReal (b - a) ≤ ENNReal.ofReal (edges.card : ℝ) := calc
    ENNReal.ofReal (b - a) = volume (Ioo a b) := by rw [Real.volume_Ioo]
    _ ≤ volume ((exceptions : Set ℝ) ∪ ⋃ e ∈ edges, Icc (lo e) (hi e)) := measure_mono hcover
    _ ≤ volume (exceptions : Set ℝ) + volume (⋃ e ∈ edges, Icc (lo e) (hi e)) :=
      measure_union_le _ _
    _ = volume (⋃ e ∈ edges, Icc (lo e) (hi e)) := by rw [hzero, zero_add]
    _ ≤ ∑ e ∈ edges, volume (Icc (lo e) (hi e)) :=
      measure_biUnion_finset_le edges (fun e => Icc (lo e) (hi e))
    _ ≤ ∑ _e ∈ edges, (1 : ENNReal) := by
      refine Finset.sum_le_sum fun e he => ?_
      rw [Real.volume_Icc]
      simpa using ENNReal.ofReal_le_ofReal (hspan e he)
    _ = ENNReal.ofReal (edges.card : ℝ) := by simp
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol

/-- Euler's equality and the side budget give the desired edge bound for a
triangle-free drawing once the two exterior visibility families are supplied. -/
theorem edge_bound_of_side_budget {E F : Type*} [DecidableEq E]
    (edges : Finset E) (faces : Finset F) (incident : E → F → Prop)
    [∀ e f, Decidable (incident e f)] (upper lower : Finset E) (n : ℕ) (D : ℝ)
    (hu : upper ⊆ edges) (hl : lower ⊆ edges)
    (hEuler : n + faces.card = edges.card + 1)
    (hdegree : ∀ f ∈ faces, 4 ≤ (edges.filter fun e => incident e f).card)
    (hbudget : ∀ e ∈ edges, (faces.filter (incident e)).card +
      (if e ∈ upper then 1 else 0) + (if e ∈ lower then 1 else 0) ≤ 2)
    (hupper : D ≤ upper.card) (hlower : D ≤ lower.card) :
    (edges.card : ℝ) ≤ 2 * n - 2 - D := by
  have hflip : (∑ e ∈ edges, (faces.filter (incident e)).card) =
      ∑ f ∈ faces, (edges.filter fun e => incident e f).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := incident) (s := edges) (t := faces)
  have hfour : 4 * faces.card ≤ ∑ f ∈ faces, (edges.filter fun e => incident e f).card := calc
    4 * faces.card = ∑ _f ∈ faces, 4 := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum hdegree
  have count (u : Finset E) (hu' : u ⊆ edges) :
      (∑ e ∈ edges, (if e ∈ u then 1 else 0 : ℕ)) = u.card := by
    have hfilter : edges.filter (fun e => e ∈ u) = u := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun h => ⟨hu' h, h⟩⟩
    rw [← Finset.card_filter, hfilter]
  have hsum := Finset.sum_le_sum hbudget
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hflip, count upper hu, count lower hl] at hsum
  have hcap : (∑ f ∈ faces, (edges.filter fun e => incident e f).card) +
      upper.card + lower.card ≤ edges.card * 2 := by simpa using hsum
  have hnat : 2 * edges.card + upper.card + lower.card + 4 ≤ 4 * n := by omega
  have hreal : 2 * (edges.card : ℝ) + upper.card + lower.card + 4 ≤ 4 * n := by
    exact_mod_cast hnat
  linarith

end W57.OuterDiameter

#print axioms W57.OuterDiameter.width_le_card_of_cover
#print axioms W57.OuterDiameter.edge_bound_of_side_budget
