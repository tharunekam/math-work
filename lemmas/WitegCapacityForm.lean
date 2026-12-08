prelude
import WitegForest
import WitegSixSlabFloor
import WitegCapacityIndex

/-! Identify the capacity computed in the forest dispatcher with the individual
donor floors for which the residual abundance estimate was proved. -/
namespace WitegForest

private theorem future_eq (c : Config) (L : Nat) (tags : List Nat) :
    ((List.range 6).flatMap (fun j => candidates c (L * 2^j) tags)) =
      WitegSixSlabFloor.sixCandidates L c.w tags (WitegDonorFilter.permitted c.w) := by
  have starts : (List.range 6).map (fun j => L * 2^j) = WitegSixSlabFloor.slabStarts L := by
    change [L*1,L*2,L*4,L*8,L*16,L*32] = [L,2*L,4*L,8*L,16*L,32*L]
    simp [Nat.mul_comm]
  unfold WitegSixSlabFloor.sixCandidates
  rw [← starts, List.flatMap_map]
  rfl

/-- A positive available tag has exactly the price proved sound by
`WitegSixSlabFloor.covered_capacity_floor`. This includes tags for which
no donor appears in the six examined slabs. -/
theorem capacity_eq_proved_floors (c : Config) (L : Nat) (tags : List Nat)
    (positive : ∀ q ∈ tags, 0 < q) :
    capacity c L tags = Fraction.product (tags.map fun q =>
      ceiling (max (max L (2*q-1)) (WitegSixSlabFloor.tagFloor L c.Z c.w tags
        (WitegDonorFilter.permitted c.w) q))) := by
  unfold capacity
  rw [future_eq]
  apply congrArg Fraction.product
  apply List.map_congr_left
  intro q hq
  let future := WitegSixSlabFloor.sixCandidates L c.w tags (WitegDonorFilter.permitted c.w)
  let defaultFloor := WitegSixSlabFloor.cutoff L c.Z q
  change ceiling (max L (max (2*q-1) (WitegCapacityIndex.fastFloor tags q defaultFloor future))) =
    ceiling (max (max L (2*q-1)) (WitegCapacityIndex.referenceFloor tags q defaultFloor future))
  rw [WitegCapacityIndex.fast_eq_reference (positive q hq), Nat.max_assoc]

end WitegForest
