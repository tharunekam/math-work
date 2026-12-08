prelude
import WitegRecordedBlock
import WitegGenuineDispatch
import RowClosure
import GenuineFloorOrder

namespace WitegUpper5849
open WitegForest WitegTagCancellation WitegRefinedPrices WitegRecordedMass WitegRecordedBlock
open WitegGenuineDispatch WitegRow5849 WitegPrimePoolCover

/-- At a matched upper block, the numerical floors pay for every pending
donor apart from its terminal charge. -/
theorem pending_at {c : Config} {z m d : Nat} {stripped : Nat → Nat} {s : State}
    {ps : List Nat} {es : List (List Entry)} {floors : List (Nat × Nat)}
    (base : c.w=5849) (largeZ : 2^53 ≤ z) (strict : d<m)
    (live : Live c z m d stripped s ps) (keys : floors.map Prod.fst = s.tags)
    (cert : checkedFloors 5849 (effective s) (2^53) s.tags es floors = true) :
    0 ≤ floorProduct floors ∧ product (fun p => ratio (max 2 p)) ps ≤
      floorProduct floors * endpoints stripped ps := by
  let L := effective s
  have old : s.lower ≤ L := Nat.le_max_left .. 
  have hL : 2 ≤ L := by have := live.large; omega
  have even : L%2=0 := WitegBalanceJump.even_cutoff (by have := live.large; omega) live.even
  have cert' : checkedFloors c.w L (2^53) s.tags es floors = true := by
    rw [base]; exact cert
  let height := fun q => max (max L (2*q-1))
    (WitegSixSlabFloor.tagFloor L (2^53) c.w s.tags (genuine c.w) q)
  have dominates (q f : Nat) (mem : (q,f) ∈ floors) : 2 ≤ f ∧ f ≤ height q := by
    have tag : q ∈ floors.map Prod.fst := List.mem_map.mpr ⟨(q,f),mem,rfl⟩
    rw [keys] at tag
    have hp := (live.resources q (List.mem_append_left _ tag)).1
    refine ⟨?_,recorded_le_genuine_floor cert' mem hp⟩
    rw [recorded_floor_le cert' mem]
    exact Nat.le_trans hL (Nat.le_max_left ..)
  obtain ⟨positive,comparison⟩ := recorded_prices s.tags height floors
    (fun q h => keys ▸ h) dominates
  refine ⟨Rat.le_trans positive comparison,?_⟩
  have range : ∀ p ∈ ps, L ≤ p := WitegBalanceJump.covers live.balance strict
    (by decide) (fun p hp => (live.ground p hp).1)
  apply pending_bound (z:=z) stripped hL even (by omega : 2 ≤ c.w) live.pool live.sizes
    (fun q h => (live.resources q h).2) live.ledger _ keys dominates
  intro p hp
  obtain ⟨_,permitted,k,i,j,hk,odd,form⟩ := live.ground p hp
  have earlyOK : early c.w p = true := (Bool.and_eq_true_iff.mp permitted).1
  exact ⟨range p hp,genuine_iff.mpr ⟨earlyOK,(live.resources p (List.mem_append_right _ hp)).2⟩,
    k,i,j,hk,odd,form,fun _ => Nat.le_trans (Nat.min_le_right ..) largeZ⟩

#print axioms pending_at
end WitegUpper5849
