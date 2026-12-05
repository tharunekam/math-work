import TwoRowPins
import RareIsometry
import SmallCardinalities

namespace Erdos132.TwoRowFamily

open Erdos132.CollinearRare Finset
open OMA.S_erdos_132 (rareDistances)

/-- After a rigid change of coordinates, each site lies on one of two horizontal lines. -/
def OnTwoParallelLines (A : Finset Plane) : Prop :=
  ∃ (f : Plane ≃ᵢ Plane) (a b : ℝ), ∀ x ∈ A, (f x) 1 = a ∨ (f x) 1 = b

theorem linear_bound (A : Finset Plane) (rows : OnTwoParallelLines A) :
    A.card ≤ 6 * (rareDistances A).card + 2 := by
  obtain ⟨f,a,b,rows⟩ := rows
  have on (x : Plane) (hx : x ∈ A.map f.toEquiv.toEmbedding) : x 1 = a ∨ x 1 = b := by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
    exact rows p hp
  simpa only [card_map, Erdos132.RareIsometry.rareDistances_map] using
    Erdos132.TwoRowPins.linear_bound (A.map f.toEquiv.toEmbedding) a b on

/-- Both assertions of Erdős 132 for arbitrary subsets of two parallel lines. -/
theorem both :
    (∀ A : Finset Plane, OnTwoParallelLines A → 5 ≤ A.card → 2 ≤ (rareDistances A).card) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ A : Finset Plane, OnTwoParallelLines A →
      N ≤ A.card → k ≤ (rareDistances A).card) := by
  constructor
  · intro A rows lower
    by_cases small : A.card ≤ 8
    · exact Erdos132.SmallCardinalities.five_through_eight A lower small
    · have bound := linear_bound A rows
      omega
  · intro k
    refine ⟨6*k+3, ?_⟩
    intro A rows size
    have bound := linear_bound A rows
    omega

end Erdos132.TwoRowFamily

#print axioms Erdos132.TwoRowFamily.linear_bound
#print axioms Erdos132.TwoRowFamily.both
