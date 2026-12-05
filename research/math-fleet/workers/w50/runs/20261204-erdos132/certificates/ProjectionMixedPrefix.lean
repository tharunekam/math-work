module
public import ProjectionMixedIndex
public section
namespace Erdos132.Coverage.ProjectionMixedIndex

open Erdos132.Coverage.Catalogue Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionDescentIndex Erdos132.Coverage.TriangleJoin

/-- A completed initial segment has an unconditional classifier even while larger
catalogue roots are still being checked. -/
theorem classify_prefix (bits upper : Nat) (finished : InMask bits)
    (covers : ∀ i : Id, i.val ≤ upper → sites i = 6 → ReducedExcluded.excluded i = false →
      bits.testBit i.val = true) :
    ∀ i : Id, i.val ≤ upper → sites i = 6 → ReducedExcluded.excluded i = false →
      ∀ t : Triple, Classified (ambient (codes i) t) := by
  have byIndex (n : Nat) : ∀ i : Id, i.val = n → i.val ≤ upper → sites i = 6 →
      ReducedExcluded.excluded i = false → ∀ t : Triple, Classified (ambient (codes i) t) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i eq bound six live t
      rcases finished i (covers i bound six live) t with yes | ⟨j, lt, jsix, jlive, reduced, emb⟩
      · exact yes
      · exact ProjectionDescent.classified_of_embedding emb
          (ih j.val (eq ▸ lt) j rfl (Nat.le_trans (Nat.le_of_lt lt) bound) jsix jlive reduced)
  intro i
  exact byIndex i.val i rfl

end Erdos132.Coverage.ProjectionMixedIndex
#print axioms Erdos132.Coverage.ProjectionMixedIndex.classify_prefix
