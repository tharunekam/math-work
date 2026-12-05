import W390SecondaryCost
import W390LayerPolynomial

/-! Exact edit cost of the explicit clean repair in every positive unequal-size blowup. -/
namespace W390UnequalAttainment

open W390AnchoredWitness W390WeightedBoundary W390UnequalWeights
open W390Representatives W390WeightedTransversals W390WeightedBlowup W390Clone

def polynomial (q M : ℕ) := 420681960*q^3 + 353551860*(q^2*M) + 122974560*(q*M^2)

def layers (H : Graph) (q M : ℕ) :=
  layerCost H 0*q^3 + layerCost H 1*(q^2*M) + layerCost H 2*(q*M^2) + layerCost H 3*M^3

variable {V : Type*} [Fintype V]

/-- Partition the weighted symmetric difference by the number of heavy vertices. -/
theorem weighted_cost_layers (c : V → Vertex) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i)
    (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) : weightedCost c witness H = layers H q M := by
  rw [W390LayerPolynomial.weighted_cost c q M sizes H hH]
  unfold layers
  ac_rfl

/-- The joint minimizer of the three finite coefficients realizes this cubic exactly. -/
theorem minimizing_cost (q M : ℕ) : layers minimizingGraph q M = polynomial q M := by
  obtain ⟨d,b,a,h⟩ := minimizing_layers
  simp only [layers, polynomial, d, b, a, h, zero_mul, add_zero]

private theorem positive_fibers (c : V → Vertex) (q M : ℕ) (hq : 0 < q) (hM : 0 < M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i) :
    ∀ i, 0 < Fintype.card (Fiber c i) := by
  have pos : ∀ i : Vertex, 0 < baseSize i := by decide +kernel
  intro i
  rw [sizes, classSize]
  apply Nat.mul_pos (pos i)
  split <;> assumption

variable [DecidableEq V]

/-- Pulling the explicit minimizer back along the coloring produces a clean uniform repair. -/
theorem attained (c : V → Vertex) (q M : ℕ) (hq : 0 < q) (hM : 0 < M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i) :
    pull c minimizingGraph ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean (pull c minimizingGraph) ∧
      (pull c witness \ pull c minimizingGraph).card + (pull c minimizingGraph \ pull c witness).card =
        polynomial q M := by
  obtain ⟨hc, he⟩ := clean_repair_attained c (positive_fibers c q M hq hM sizes)
    witness minimizingGraph witness_uniform minimizing_uniform
    ((cleanOn_univ_iff minimizingGraph minimizing_uniform).2 minimizing_clean)
  refine ⟨pull_uniform c minimizingGraph, (cleanOn_univ_iff _ (pull_uniform c minimizingGraph)).1 hc, ?_⟩
  rw [← edits_card, he, weighted_cost_layers c q M sizes minimizingGraph minimizing_uniform,
    minimizing_cost]

/-- A bound on all nine-vertex repairs proves exact optimality against arbitrary host edits. -/
theorem optimum_of_base_lower (c : V → Vertex) (q M : ℕ) (hq : 0 < q) (hM : 0 < M)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i)
    (lower : ∀ H : Graph, H ⊆ Finset.univ.powersetCard 3 → W390Structure.Clean H →
      polynomial q M ≤ layers H q M) :
    IsLeast {n : ℕ | ∃ H : Finset (Finset V), H ⊆ Finset.univ.powersetCard 3 ∧
      W390Structure.Clean H ∧ n = (pull c witness \ H).card + (H \ pull c witness).card}
      (polynomial q M) := by
  obtain ⟨uniform, clean, cost⟩ := attained c q M hq hM sizes
  refine ⟨⟨pull c minimizingGraph, uniform, clean, cost.symm⟩, ?_⟩
  rintro _ ⟨H, hH, hc, rfl⟩
  rw [← edits_card]
  apply clean_repair_lower c (positive_fibers c q M hq hM sizes) witness H witness_uniform hH
    ((cleanOn_univ_iff H hH).2 hc)
  intro B hB hcB
  rw [weighted_cost_layers c q M sizes B hB]
  exact lower B hB ((cleanOn_univ_iff B hB).1 hcB)

end W390UnequalAttainment
