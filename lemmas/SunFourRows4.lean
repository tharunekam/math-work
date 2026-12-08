import SunFourEntries

namespace SunFiniteFourMillion
open SunBitset SunFiniteCoverage SunResidueMask
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4194306

theorem row_4 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 4 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_5 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 5 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_6 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 6 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

theorem row_7 (j : Nat) (lo : 0 ≤ j) (hi : j < 262144) :
    (supplied (selected.map offset) 7 entries).testBit j = true := by
  apply covers_interval (L := 0) (k := 262144) _ j lo (by omega)
  decide +kernel

end SunFiniteFourMillion
