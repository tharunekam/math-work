import SunFourEntries

namespace SunFiniteFourMillion
open SunBitset SunFiniteCoverage SunResidueMask
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4194306

theorem row_0 (j : Nat) (lo : 1 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 0 entries).testBit j = true := by
  apply covers_interval (L := 1) (k := 262143) _ j lo (by omega)
  decide +kernel

theorem row_1 (j : Nat) (lo : 1 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 1 entries).testBit j = true := by
  apply covers_interval (L := 1) (k := 262143) _ j lo (by omega)
  decide +kernel

theorem row_2 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 2 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_3 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 3 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

end SunFiniteFourMillion
