import SharpSinkGraphs

/-! Bounds for arbitrary maps with controlled signed preimage counts.
In a parity orientation, the signs distinguish the two input shores. -/

noncomputable section

namespace MathFleet.W58.SignedFiberScores

open Finset SimpleGraph
open scoped BigOperators Classical

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

def fiberMass (F : X → Y) (s : X → ℝ) (y : Y) : ℝ :=
  ∑ x, if F x = y then s x else 0

theorem regroup (F : X → Y) (s : X → ℝ) (w : Y → ℝ) :
    ∑ x, s x * w (F x) = ∑ y, fiberMass F s y * w y := by
  unfold fiberMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

theorem upper (F : X → Y) (s : X → ℝ) (w : Y → ℝ)
    (h : ∀ y, |fiberMass F s y| ≤ 1) :
    ∑ x, s x * w (F x) ≤ ∑ y, |w y| := by
  rw [regroup]
  apply Finset.sum_le_sum
  intro y _
  calc
    fiberMass F s y * w y ≤ |fiberMass F s y * w y| := le_abs_self _
    _ = |fiberMass F s y| * |w y| := abs_mul _ _
    _ ≤ 1 * |w y| := mul_le_mul_of_nonneg_right (h y) (abs_nonneg _)
    _ = _ := one_mul _

omit [Fintype Y] in
theorem fiberMass_of_bijective (F : X → Y) (hF : Function.Bijective F)
    (s : X → ℝ) (x : X) : fiberMass F s (F x) = s x := by
  classical
  have eqx (z : X) : (F z = F x) ↔ z = x := ⟨fun h => hF.1 h, congrArg F⟩
  simp [fiberMass, eqx]

omit [Fintype Y] in
theorem unit_bound_of_bijective (F : X → Y) (hF : Function.Bijective F)
    (s : X → ℝ) (hs : ∀ x, |s x| ≤ 1) : ∀ y, |fiberMass F s y| ≤ 1 := by
  intro y
  obtain ⟨x, rfl⟩ := hF.2 y
  rw [fiberMass_of_bijective F hF s]
  exact hs x

#print axioms regroup
#print axioms upper
#print axioms unit_bound_of_bijective

open MathFleet.W58.SinkOutmap MathFleet.W58.WeightedSinkProfile
open MathFleet.W58.SinkGraphExtremum

/-- Every pattern has at most one more preimage on one input shore than on the other. -/
def UnitFibers {n : ℕ} (F : Cube (Fin n) → Cube (Fin n)) : Prop :=
  ∀ y, |fiberMass F vertexSign y| ≤ 1

theorem weighted_upper_of_unit {n : ℕ} (F : Cube (Fin n) → Cube (Fin n))
    (hF : UnitFibers F) (a : Fin n → ℝ) :
    (∑ i, a i * rowTotal F i) ≤ ∑ y : Cube (Fin n), |score a y| := by
  rw [weighted_sum]
  exact upper F vertexSign (score a) hF

theorem unit_of_separates {n : ℕ} (F : Cube (Fin n) → Cube (Fin n))
    (hF : Separates F) : UnitFibers F := by
  apply unit_bound_of_bijective F (bijective_of_separates hF)
  intro x
  by_cases h : Even (weight x) <;> simp [vertexSign, h]

/-- Weighted signed edge totals attained by square-free graphs with unit signed fibers. -/
def graphScores {n : ℕ} (a : Fin n → ℝ) : Set ℝ :=
  {r | ∃ H : SimpleGraph (Cube (Fin n)),
    H ≤ hypercube n ∧ (¬ cycleGraph 4 ⊑ H) ∧ UnitFibers (fromGraph H) ∧
      (∑ i, a i * rowTotal (fromGraph H) i) = r}

theorem exact_graph_score {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    IsGreatest (graphScores a) (∑ y : Cube (Fin n), |score a y|) := by
  obtain ⟨F, hs, hatt⟩ :=
    MathFleet.W58.WeightedSinkAttainment.exists_weighted_max hn a
  constructor
  · refine ⟨MathFleet.W58.SinkGraphBridge.graph F hs,
      MathFleet.W58.SinkGraphBridge.graph_le F hs,
      MathFleet.W58.SinkGraphBridge.graph_free F hs, ?_, ?_⟩
    · rw [fromGraph_graph F hs]
      exact unit_of_separates F hs
    · rw [fromGraph_graph F hs]
      exact hatt
  · rintro r ⟨H, _, _, hf, rfl⟩
    exact weighted_upper_of_unit _ hf a

#print axioms weighted_upper_of_unit
#print axioms exact_graph_score

end MathFleet.W58.SignedFiberScores
