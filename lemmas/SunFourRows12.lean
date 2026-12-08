import SunFourEntries

namespace SunFiniteFourMillion
open SunBitset SunFiniteCoverage SunResidueMask
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4194306

theorem row_12 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 12 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_13 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 13 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_14 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 14 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_15 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 15 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

end SunFiniteFourMillion
