import MiddleDegreeArithmetic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos132.SecondDistanceCharge

/-- Outer and inner blue degrees are charged using the directed middle incidences.
Only their total degree and the equality of global indegrees and outdegrees are used. -/
theorem at_vertex {outer inner sent received : ℕ}
    (outer_four : outer ≤ 4) (inner_two : inner ≤ 2)
    (three : outer = 3 → inner ≤ 1) (four : outer = 4 → inner = 0)
    (middle : outer ≤ sent + 2) (path_degree : sent + received ≤ 2)
    (receives : 0 < received → inner = 0) :
    2 * outer + inner + received ≤ 6 + sent := by
  exact MiddleDegreeArithmetic.at_vertex outer_four inner_two three four middle path_degree receives

theorem outer_count {α : Type*} (S : Finset α) (outer inner sent received : α → ℕ)
    (bounds : ∀ v ∈ S, outer v ≤ 4 ∧ inner v ≤ 2 ∧ (outer v = 3 → inner v ≤ 1)
      ∧ (outer v = 4 → inner v = 0) ∧ outer v ≤ sent v + 2
      ∧ sent v + received v ≤ 2 ∧ (0 < received v → inner v = 0))
    (balance : (∑ v ∈ S, sent v) = ∑ v ∈ S, received v) :
    2 * (∑ v ∈ S, outer v) + (∑ v ∈ S, inner v) ≤ 6 * S.card := by
  have localBound : ∀ v ∈ S, 2 * outer v + inner v + received v ≤ 6 + sent v := by
    intro v hv
    obtain ⟨a,b,c,d,e,f,g⟩ := bounds v hv
    exact at_vertex a b c d e f g
  have summed := Finset.sum_le_sum localBound
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul] at summed
  rw [balance, Nat.mul_comm S.card 6] at summed
  omega

/-- If every inner point has two outer blue neighbors and no blue edge is
inner--inner, the local charges prove the sharp bound without classifying components. -/
theorem total_count {α : Type*} (S : Finset α) (outer inner sent received : α → ℕ)
    {innerCount directedEdges : ℕ}
    (bounds : ∀ v ∈ S, outer v ≤ 4 ∧ inner v ≤ 2 ∧ (outer v = 3 → inner v ≤ 1)
      ∧ (outer v = 4 → inner v = 0) ∧ outer v ≤ sent v + 2
      ∧ sent v + received v ≤ 2 ∧ (0 < received v → inner v = 0))
    (balance : (∑ v ∈ S, sent v) = ∑ v ∈ S, received v)
    (inner_degree : (∑ v ∈ S, inner v) = 2 * innerCount)
    (all_edges : directedEdges = (∑ v ∈ S, outer v) + 2 * (∑ v ∈ S, inner v)) :
    directedEdges ≤ 3 * (S.card + innerCount) := by
  exact MiddleDegreeArithmetic.sum_bound (outer_count S outer inner sent received bounds balance)
    inner_degree all_edges

#print axioms Erdos132.SecondDistanceCharge.total_count
end Erdos132.SecondDistanceCharge
