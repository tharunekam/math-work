module
public import CoverageCatalogue
public section

namespace Erdos132.Coverage.SixBounds

open Erdos132.Coverage.Catalogue

@[expose] def block (page : Nat) : Bool :=
  (List.range 64).all fun offset =>
    let n := page*64+offset
    if h : n < 5525 then decide (sites ⟨n,h⟩ = 6 → 524 ≤ n ∧ n ≤ 5469) else true

set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem blocks_checked : (List.range 87).all block = true := by decide

/-- The six-site models are exactly within the numeric span needed for the
split into 4,835 impossible roots and 111 retained roots. -/
theorem range_of_six (i : Id) (six : sites i = 6) : 524 ≤ i.val ∧ i.val ≤ 5469 := by
  have page : i.val/64 < 87 := by have := i.isLt; omega
  have offset : i.val%64 < 64 := Nat.mod_lt _ (by decide)
  have outer := List.all_eq_true.mp blocks_checked (i.val/64) (List.mem_range.mpr page)
  have inner := List.all_eq_true.mp outer (i.val%64) (List.mem_range.mpr offset)
  have address : i.val/64*64+i.val%64 = i.val := by omega
  have result : decide (sites i = 6 → 524 ≤ i.val ∧ i.val ≤ 5469) = true := by
    simpa only [address,dif_pos i.isLt] using inner
  exact of_decide_eq_true result six

end Erdos132.Coverage.SixBounds

#print axioms Erdos132.Coverage.SixBounds.range_of_six
