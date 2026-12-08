prelude
import WitegOrdinaryTerminals
import WitegCapacityBound
import WitegBalanceLower
import WitegRecordedBlock
import WitegRepeatedUpper

namespace WitegDispatchPos
open WitegForest WitegGenuineDispatch WitegRecordedBlock WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

theorem base_pos (w e : Nat) (mode : Mode) (hw : 0<w) : 0<(makeConfig w e mode).base.den := by
  change 0<(Fraction.product [factor (2^128),factor (w^32),factor ((2^e)^2)]).den
  refine (Fraction.product_rep _ ?_).stored_pos
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact Nat.two_pow_pos _
  · exact Nat.pow_pos hw
  · exact Nat.pow_pos (Nat.two_pow_pos _)

theorem capacity_pos (c : Config) (L : Nat) (tags : List Nat) (hL : 2≤L)
    (ht : ∀q∈tags,0<q) : 0<(capacity c L tags).den := by
  rw [capacity_eq_proved_floors c L tags ht]
  refine (Fraction.product_rep _ ?_).stored_pos
  intro x hx
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
  change 0<max (max L (2*q-1)) _ - 1
  have bound : 2 ≤ max (max L (2*q-1)) (WitegSixSlabFloor.tagFloor L c.Z c.w tags
      (WitegDonorFilter.permitted c.w) q) :=
    Nat.le_trans hL (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
  omega

#print axioms base_pos
#print axioms capacity_pos
end WitegDispatchPos
