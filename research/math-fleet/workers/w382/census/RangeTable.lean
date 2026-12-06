import TwoBlockCensus

namespace Erdos142Interval90.TwoBlockCensus
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

/-- A catalogue whose leaf indices are relative to their physical word range.
Its packed truth table can be checked independently of the list traversal. -/
inductive RangeTable where
  | page (offsets : List Nat)
  | split (cut : Nat) (lo hi : RangeTable)

def RangeTable.bits : RangeTable → Nat
  | .page ws => listed ws
  | .split cut lo hi => append lo.bits hi.bits cut

def RangeTable.words : RangeTable → Nat → List Nat
  | .page ws, base => ws.map (fun w => base+w)
  | .split cut lo hi, base => lo.words base ++ hi.words (base+cut)

theorem RangeTable.member (t : RangeTable) (base value : Nat) (present : t.bits.testBit value = true) :
    base+value ∈ t.words base := by
  induction t generalizing value base with
  | page ws =>
    exact List.mem_map.mpr ⟨value,mem_of_listed ws present,rfl⟩
  | split cut lo hi ihLo ihHi =>
    rw [RangeTable.bits,append_get] at present
    by_cases lower : value < cut
    · exact List.mem_append_left _ (ihLo base value (by simpa only [if_pos lower] using present))
    · have right := ihHi (base+cut) (value-cut) (by simpa only [if_neg lower] using present)
      have eq : base+cut+(value-cut)=base+value := by omega
      rw [eq] at right
      exact List.mem_append_right _ right

theorem segment_member {board start n k : Nat} {s : Nat → Bool} (free : Free s board)
    (room : start+n ≤ board) (counted : count s start n = k) (t : RangeTable)
    (coverage : validMasks n k &&& t.bits = validMasks n k) : mask s start n ∈ t.words 0 := by
  have legal : Free (fun i => s (start+i)) n := free_translate free room
  have size : count (fun i => s (start+i)) 0 n = k := by
    simpa only [count_translate,Nat.add_zero] using counted
  have entry := valid_member legal size
  have covered := congrArg (fun u : Nat => u.testBit (mask s start n)) coverage
  have hit : (validMasks n k).testBit (mask s start n) = true := by
    simpa only [shift_mask,Nat.add_zero] using entry
  simp only [Nat.testBit_and,hit,Bool.true_and] at covered
  simpa only [Nat.zero_add] using t.member 0 (mask s start n) covered

end Erdos142Interval90.TwoBlockCensus
