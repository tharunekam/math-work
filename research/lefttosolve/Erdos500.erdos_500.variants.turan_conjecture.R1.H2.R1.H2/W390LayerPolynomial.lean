import W390BoundaryLayers
import W390UnequalWeights
import W390WeightedMinimum

/-! The full cost of a base repair is its cubic polynomial in the two class sizes. -/

namespace W390LayerPolynomial

open W390WeightedBoundary W390AnchoredWitness W390UnequalWeights
open W390Representatives W390WeightedTransversals W390WeightedBlowup

theorem weighted_cost {V : Type*} [Fintype V] (c : V → Vertex) (q M : ℕ)
    (sizes : ∀ i, Fintype.card (Fiber c i) = classSize baseSize heavy q M i)
    (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    weightedCost c witness H =
      layerCost H 3*M^3 + layerCost H 2*(q*M^2) + layerCost H 1*(q^2*M) + layerCost H 0*q^3 := by
  classical
  let D := edits witness H
  have uniform (e : Finset Vertex) (he : e ∈ D) : e.card = 3 := by
    rcases Finset.mem_union.mp he with h | h
    · exact (Finset.mem_powersetCard.mp (witness_uniform (Finset.mem_sdiff.mp h).1)).2
    · exact (Finset.mem_powersetCard.mp (hH (Finset.mem_sdiff.mp h).1)).2
  have layer (j : ℕ) : layerCost H j =
      ∑ e ∈ D, if (e ∩ heavy).card = j then coefficient baseSize e else 0 := by
    change (∑ e ∈ D.filter (fun e => (e ∩ heavy).card = j), coefficient baseSize e) = _
    rw [Finset.sum_filter]
  change (∑ e ∈ D, weight c e) = _
  rw [layer 3, layer 2, layer 1, layer 0]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have card := uniform e he
  have parts := Finset.card_inter_add_card_sdiff e heavy
  have possibilities : (e ∩ heavy).card = 0 ∨ (e ∩ heavy).card = 1 ∨
      (e ∩ heavy).card = 2 ∨ (e ∩ heavy).card = 3 := by omega
  rw [weight_eq c baseSize heavy e q M sizes]
  rcases possibilities with z | z | z | z
  · have other : (e \ heavy).card = 3 := by omega
    simp [z, other]
  · have other : (e \ heavy).card = 2 := by omega
    simp [z, other, Nat.mul_comm M (q ^ 2)]
  · have other : (e \ heavy).card = 1 := by omega
    simp [z, other, Nat.mul_comm (M ^ 2) q]
  · have other : (e \ heavy).card = 0 := by omega
    simp [z, other]

end W390LayerPolynomial
