import W18Counting
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Regularity and degree-excess budgets for C₄-free graphs

These consequences of the local two-path count support the w18 research on
Erdős 552(ii). In particular, regularity follows below `d²` vertices; it is not
asserted in the much larger slack range needed for an arbitrary fixed Ramsey
deficit. No root conjecture is proved by this file.
-/

namespace W18Regularity

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A minimum-degree bound also controls every individual degree through the
local count of nonreturning walks of length two. -/
theorem degree_mul_pred_le (hC4 : ¬ (cycleGraph 4).IsContained G)
    (d : ℕ) (hdeg : ∀ u, d ≤ G.degree u) (v : V) :
    G.degree v * (d - 1) ≤ Fintype.card V - 1 := by
  calc
    _ = ∑ _u ∈ G.neighborFinset v, (d - 1) := by simp
    _ ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) :=
      Finset.sum_le_sum (fun u _ => Nat.sub_le_sub_right (hdeg u) 1)
    _ ≤ Fintype.card V - 1 := W18Counting.neighbor_degree_capacity G hC4 v

/-- A cardinality bound places all degrees in a specified finite interval.
The statement remains valid for `d = 0` or `d = 1`, when its cardinality
hypothesis can only hold on an empty vertex type. -/
theorem degree_le_add_of_card_le_mul_pred
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d k : ℕ)
    (hdeg : ∀ u, d ≤ G.degree u)
    (hcard : Fintype.card V ≤ (d + k + 1) * (d - 1)) (v : V) :
    G.degree v ≤ d + k := by
  by_contra h
  have hlarge : d + k + 1 ≤ G.degree v := by omega
  have hmul := (Nat.mul_le_mul_right (d - 1) hlarge).trans
    (degree_mul_pred_le G hC4 d hdeg v)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  omega

/-- Below `d²` vertices, a C₄-free graph with minimum degree at least `d ≥ 2`
has every degree exactly `d`. -/
theorem degree_eq_of_card_lt_sq
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u) (hcard : Fintype.card V < d ^ 2) (v : V) :
    G.degree v = d := by
  have hpred : d - 1 + 1 = d := by omega
  have hband : Fintype.card V ≤ (d + 0 + 1) * (d - 1) := by
    nlinarith
  have hupper := degree_le_add_of_card_le_mul_pred G hC4 d 0 hdeg hband v
  have hlower := hdeg v
  omega

/-- The same cardinality criterion in Mathlib's regularity predicate. -/
theorem isRegularOfDegree_of_card_lt_sq
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d : ℕ) (hd : 2 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u) (hcard : Fintype.card V < d ^ 2) :
    G.IsRegularOfDegree d :=
  fun v => degree_eq_of_card_lt_sq G hC4 d hd hdeg hcard v

/-- If the order exceeds `d(d-1)+1` by at most `r`, the local degree excesses
consume at most that same budget. -/
theorem local_excess_budget
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d r : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u)
    (hcard : Fintype.card V ≤ d * (d - 1) + 1 + r) (v : V) :
    (G.degree v - d) * (d - 1) +
      (∑ u ∈ G.neighborFinset v, (G.degree u - d)) ≤ r := by
  have hcapacity := W18Counting.neighbor_degree_excess_capacity G hC4 d hd hdeg v
  have hv : G.degree v = d + (G.degree v - d) := by have := hdeg v; omega
  have hcard' : Fintype.card V - 1 ≤ d * (d - 1) + r := by omega
  rw [hv, Nat.add_mul] at hcapacity
  omega

/-- In particular, each unit of degree above the minimum costs `d-1` units
of the available order slack. -/
theorem degree_excess_mul_pred_le
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d r : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u)
    (hcard : Fintype.card V ≤ d * (d - 1) + 1 + r) (v : V) :
    (G.degree v - d) * (d - 1) ≤ r := by
  have h := local_excess_budget G hC4 d r hd hdeg hcard v
  omega

/-- Slack strictly below `d-1` forces regularity. Unlike the square-order
formulation, this theorem states the exact boundary in the local budget. -/
theorem isRegularOfDegree_of_slack_lt_pred
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d r : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u)
    (hcard : Fintype.card V ≤ d * (d - 1) + 1 + r) (hr : r < d - 1) :
    G.IsRegularOfDegree d := by
  intro v
  have hbudget := degree_excess_mul_pred_le G hC4 d r hd hdeg hcard v
  have hlower := hdeg v
  by_contra hne
  have he : 1 ≤ G.degree v - d := by omega
  have hmul := Nat.mul_le_mul_right (d - 1) he
  simp only [one_mul] at hmul
  omega

/-- The global two-path bound gives a degree-weighted budget for the total
excess above a prescribed minimum degree. -/
theorem sum_weighted_excess_le
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d r : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u)
    (hcard : Fintype.card V ≤ d * (d - 1) + 1 + r) :
    (∑ v, (G.degree v - d) * (G.degree v + d - 1)) ≤ Fintype.card V * r := by
  have hpoly (v : V) : G.degree v * (G.degree v - 1) =
      d * (d - 1) + (G.degree v - d) * (G.degree v + d - 1) := by
    have h₁ : d - 1 + 1 = d := by omega
    have h₂ : G.degree v - d + d = G.degree v := Nat.sub_add_cancel (hdeg v)
    have h₃ : G.degree v - 1 + 1 = G.degree v := by have := hdeg v; omega
    have h₄ : G.degree v + d - 1 + 1 = G.degree v + d := by omega
    nlinarith
  have hsum : (∑ v, G.degree v * (G.degree v - 1)) =
      Fintype.card V * (d * (d - 1)) +
        ∑ v, (G.degree v - d) * (G.degree v + d - 1) := by
    simp_rw [hpoly]
    rw [Finset.sum_add_distrib]
    simp
  have hbound := W18Counting.sum_degree_pred_le G hC4
  rw [hsum] at hbound
  have hcard' : Fintype.card V - 1 ≤ d * (d - 1) + r := by omega
  have hmul := Nat.mul_le_mul_left (Fintype.card V) hcard'
  rw [Nat.mul_add] at hmul
  omega

/-- Averaging the preceding budget: each unit of total degree excess costs
at least `2d-1`, which is stronger than summing the individual degree bounds. -/
theorem sum_excess_mul_two_mul_sub_one_le
    (hC4 : ¬ (cycleGraph 4).IsContained G) (d r : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ u, d ≤ G.degree u)
    (hcard : Fintype.card V ≤ d * (d - 1) + 1 + r) :
    (2 * d - 1) * (∑ v, (G.degree v - d)) ≤ Fintype.card V * r := by
  calc
    _ = ∑ v, (2 * d - 1) * (G.degree v - d) := Finset.mul_sum _ _ _
    _ ≤ ∑ v, (G.degree v - d) * (G.degree v + d - 1) := by
      apply Finset.sum_le_sum
      intro v _
      have hc : 2 * d - 1 ≤ G.degree v + d - 1 := by have := hdeg v; omega
      have hm := Nat.mul_le_mul_right (G.degree v - d) hc
      simpa only [Nat.mul_comm] using hm
    _ ≤ Fintype.card V * r := sum_weighted_excess_le G hC4 d r hd hdeg hcard

end W18Regularity

#print axioms W18Regularity.degree_mul_pred_le
#print axioms W18Regularity.degree_le_add_of_card_le_mul_pred
#print axioms W18Regularity.degree_eq_of_card_lt_sq
#print axioms W18Regularity.isRegularOfDegree_of_card_lt_sq
#print axioms W18Regularity.local_excess_budget
#print axioms W18Regularity.degree_excess_mul_pred_le
#print axioms W18Regularity.isRegularOfDegree_of_slack_lt_pred
#print axioms W18Regularity.sum_weighted_excess_le
#print axioms W18Regularity.sum_excess_mul_two_mul_sub_one_le
