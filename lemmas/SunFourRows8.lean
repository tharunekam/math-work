import SunFourEntries

namespace SunFiniteFourMillion
open SunBitset SunFiniteCoverage SunResidueMask
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4194306

theorem row_8 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 8 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_9 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 9 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_10 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 10 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_11 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 11 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

end SunFiniteFourMillion
