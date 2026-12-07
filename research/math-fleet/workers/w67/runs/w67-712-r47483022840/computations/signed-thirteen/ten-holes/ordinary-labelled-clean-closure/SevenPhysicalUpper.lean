prelude
import FleetHelpers.OrdinaryRestriction
import FleetHelpers.OrdinarySeven
namespace FleetHelpers.SevenPhysicalUpper
open FleetHelpers.MarkedCore
open FleetHelpers.MarkedDeletion
open FleetHelpers.RootRestriction
open FleetHelpers.OrdinaryRestriction

def indexed (p : Nat → Bool) (i : Nat) : Bool := p ((masks 7 3)[i]?.getD 0)

private theorem fourMissing (p : Nat → Bool) (a b c d : Nat)
    (one : ∃ t∈[a,b,c,d], p t=false) : (p d && p c && p b && p a)=false := by
  obtain ⟨t,ht,off⟩ := one
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> simp [off]

set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
theorem noTet {p : Nat → Bool} (safe : Ordinary 7 p) (i : Nat) (bound : i<35) :
    FleetHelpers.OrdinarySeven.containsOrdinaryTetrahedron (indexed p) i=false := by
  have casesOf : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fourMissing p 7 11 13 14 (safe 15 (by decide))
  · exact fourMissing p 7 19 21 22 (safe 23 (by decide))
  · exact fourMissing p 11 19 25 26 (safe 27 (by decide))
  · exact fourMissing p 13 21 25 28 (safe 29 (by decide))
  · exact fourMissing p 14 22 26 28 (safe 30 (by decide))
  · exact fourMissing p 7 35 37 38 (safe 39 (by decide))
  · exact fourMissing p 11 35 41 42 (safe 43 (by decide))
  · exact fourMissing p 13 37 41 44 (safe 45 (by decide))
  · exact fourMissing p 14 38 42 44 (safe 46 (by decide))
  · exact fourMissing p 19 35 49 50 (safe 51 (by decide))
  · exact fourMissing p 21 37 49 52 (safe 53 (by decide))
  · exact fourMissing p 22 38 50 52 (safe 54 (by decide))
  · exact fourMissing p 25 41 49 56 (safe 57 (by decide))
  · exact fourMissing p 26 42 50 56 (safe 58 (by decide))
  · exact fourMissing p 28 44 52 56 (safe 60 (by decide))
  · exact fourMissing p 7 67 69 70 (safe 71 (by decide))
  · exact fourMissing p 11 67 73 74 (safe 75 (by decide))
  · exact fourMissing p 13 69 73 76 (safe 77 (by decide))
  · exact fourMissing p 14 70 74 76 (safe 78 (by decide))
  · exact fourMissing p 19 67 81 82 (safe 83 (by decide))
  · exact fourMissing p 21 69 81 84 (safe 85 (by decide))
  · exact fourMissing p 22 70 82 84 (safe 86 (by decide))
  · exact fourMissing p 25 73 81 88 (safe 89 (by decide))
  · exact fourMissing p 26 74 82 88 (safe 90 (by decide))
  · exact fourMissing p 28 76 84 88 (safe 92 (by decide))
  · exact fourMissing p 35 67 97 98 (safe 99 (by decide))
  · exact fourMissing p 37 69 97 100 (safe 101 (by decide))
  · exact fourMissing p 38 70 98 100 (safe 102 (by decide))
  · exact fourMissing p 41 73 97 104 (safe 105 (by decide))
  · exact fourMissing p 42 74 98 104 (safe 106 (by decide))
  · exact fourMissing p 44 76 100 104 (safe 108 (by decide))
  · exact fourMissing p 49 81 97 112 (safe 113 (by decide))
  · exact fourMissing p 50 82 98 112 (safe 114 (by decide))
  · exact fourMissing p 52 84 100 112 (safe 116 (by decide))
  · exact fourMissing p 56 88 104 112 (safe 120 (by decide))

private theorem signedBit (p : Nat → Bool) (t : Nat) :
    (indicator p t : Int) = FleetHelpers.OrdinarySeven.bit (p t) := by
  cases h : p t <;> simp [indicator, FleetHelpers.OrdinarySeven.bit, h]

theorem countIndexed (p : Nat → Bool) :
    (edgeCount 7 p : Int) = FleetHelpers.OrdinarySeven.ordinaryCount (indexed p) := by
  change ((indicator p 7 + (indicator p 11 + (indicator p 13 + (indicator p 14 + (indicator p 19 + (indicator p 21 + (indicator p 22 + (indicator p 25 + (indicator p 26 + (indicator p 28 + (indicator p 35 + (indicator p 37 + (indicator p 38 + (indicator p 41 + (indicator p 42 + (indicator p 44 + (indicator p 49 + (indicator p 50 + (indicator p 52 + (indicator p 56 + (indicator p 67 + (indicator p 69 + (indicator p 70 + (indicator p 73 + (indicator p 74 + (indicator p 76 + (indicator p 81 + (indicator p 82 + (indicator p 84 + (indicator p 88 + (indicator p 97 + (indicator p 98 + (indicator p 100 + (indicator p 104 + (indicator p 112 + (0))))))))))))))))))))))))))))))))))) : Nat) : Int) =
    ((((((FleetHelpers.OrdinarySeven.bit (p 7)) + (FleetHelpers.OrdinarySeven.bit (p 11))) + ((FleetHelpers.OrdinarySeven.bit (p 13)) + (FleetHelpers.OrdinarySeven.bit (p 14)))) + (((FleetHelpers.OrdinarySeven.bit (p 19)) + (FleetHelpers.OrdinarySeven.bit (p 21))) + ((FleetHelpers.OrdinarySeven.bit (p 22)) + (FleetHelpers.OrdinarySeven.bit (p 25))))) + ((((FleetHelpers.OrdinarySeven.bit (p 26)) + (FleetHelpers.OrdinarySeven.bit (p 28))) + ((FleetHelpers.OrdinarySeven.bit (p 35)) + (FleetHelpers.OrdinarySeven.bit (p 37)))) + (((FleetHelpers.OrdinarySeven.bit (p 38)) + (FleetHelpers.OrdinarySeven.bit (p 41))) + ((FleetHelpers.OrdinarySeven.bit (p 42)) + ((FleetHelpers.OrdinarySeven.bit (p 44)) + (FleetHelpers.OrdinarySeven.bit (p 49))))))) + (((((FleetHelpers.OrdinarySeven.bit (p 50)) + (FleetHelpers.OrdinarySeven.bit (p 52))) + ((FleetHelpers.OrdinarySeven.bit (p 56)) + (FleetHelpers.OrdinarySeven.bit (p 67)))) + (((FleetHelpers.OrdinarySeven.bit (p 69)) + (FleetHelpers.OrdinarySeven.bit (p 70))) + ((FleetHelpers.OrdinarySeven.bit (p 73)) + ((FleetHelpers.OrdinarySeven.bit (p 74)) + (FleetHelpers.OrdinarySeven.bit (p 76)))))) + ((((FleetHelpers.OrdinarySeven.bit (p 81)) + (FleetHelpers.OrdinarySeven.bit (p 82))) + ((FleetHelpers.OrdinarySeven.bit (p 84)) + (FleetHelpers.OrdinarySeven.bit (p 88)))) + (((FleetHelpers.OrdinarySeven.bit (p 97)) + (FleetHelpers.OrdinarySeven.bit (p 98))) + ((FleetHelpers.OrdinarySeven.bit (p 100)) + ((FleetHelpers.OrdinarySeven.bit (p 104)) + (FleetHelpers.OrdinarySeven.bit (p 112))))))))
  simp only [Int.natCast_add, Int.natCast_zero, signedBit, Int.add_zero, Int.add_assoc]

theorem seven : universalCap 7 23 := by
  intro p safe
  have cap := FleetHelpers.OrdinarySeven.ordinaryUpper (indexed p) (noTet safe)
  rw [←countIndexed] at cap
  omega

theorem eight : universalCap 8 36 := globalEight seven
theorem nine : universalCap 9 54 := globalNine seven

#print axioms noTet
#print axioms countIndexed
#print axioms seven
#print axioms eight
#print axioms nine
end FleetHelpers.SevenPhysicalUpper
