prelude
import Init
import GenuineFloor
import WitegSixSlabFloor

namespace WitegPrimePoolCover
open WitegFiniteAbundance WitegSixSlabFloor

theorem bandPool_eq (L w : Nat) (tags : List Nat) :
    bandPool L w tags = sixCandidates L w tags (genuine w) := by
  have starts : (List.range 6).map (fun j => L*2^j) = slabStarts L := by
    change [L*1,L*2,L*4,L*8,L*16,L*32] = [L,2*L,4*L,8*L,16*L,32*L]
    simp only [Nat.mul_one, Nat.mul_comm]
  simp only [bandPool,sixCandidates,← starts,List.flatMap_map]

/-- The mathematical donor allocation may use the bounded true-prime
predicate throughout. Every recorded tag floor is no larger than the full
lower bound in that allocation. -/
theorem recorded_le_genuine_floor {w L Z q f : Nat} {tags : List Nat} {es : List (List Entry)}
    {floors : List (Nat × Nat)} (cert : checkedFloors w L Z tags es floors = true)
    (mem : (q,f) ∈ floors) (hq : 0<q) :
    f ≤ max (max L (2*q-1)) (tagFloor L Z w tags (genuine w) q) := by
  have bound := recorded_le_reference cert mem hq
  rw [bandPool_eq] at bound
  exact bound

#print axioms recorded_le_genuine_floor
end WitegPrimePoolCover
