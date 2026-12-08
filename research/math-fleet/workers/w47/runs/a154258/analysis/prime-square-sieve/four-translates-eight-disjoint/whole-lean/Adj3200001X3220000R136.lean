import AdjacentEightKernel
import Adj3200001X3220000P317

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3220000

private def table3219989 : List Entry := [⟨2,2,4,10368329160113⟩,⟨3,3,7,10368329159953⟩,⟨11,12,2,10368329159987⟩,⟨27,7,6,10368329160071⟩,⟨2,20,11,10368329145437⟩,⟨3,5,9,10368329158963⟩,⟨11,15,5,10368329159497⟩,⟨27,19,3,10368329155963⟩]
private theorem at3219989 : Packed 3219989 :=
  packed_of_table table3219989 (by decide +kernel) ⟨p10368329160113,p10368329159953,p10368329159987,p10368329160071,p10368329145437,p10368329158963,p10368329159497,p10368329155963,True.intro⟩ (by decide +kernel)

theorem span3219989 {m : ℕ} (lo : 3219989 ≤ m) (hi : m < 3220001) (prime : Nat.Prime m) : Packed m := by
  by_cases same : m = 3219989
  · simpa only [same] using at3219989
  · exact False.elim (no_prime_in_gap (start:=3219990) (ds:=[2,1721,2,3,2,5,2,11,2,3,2]) (by decide +kernel) (by omega) hi prime)
end A154258.AdjacentEight.Adj3200001X3220000
