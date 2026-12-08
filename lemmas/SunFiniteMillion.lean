import SunFiniteCoverage

/-! Extended finite interval for Sun restricted four-square representations. -/

namespace SunFiniteMillion
open SunFiniteCoverage
-- FINITE_BLOCK

/-- Exponent quadruples selected to cover the finite interval. The proof
uses only the resulting list and validates its full coverage in Lean. -/
def selected : List Exponents :=
  [(0,0,0,0), (2,1,1,0), (2,0,2,0), (0,4,0,1), (1,1,1,1), (0,0,0,1),
   (4,0,2,1), (0,1,0,3), (1,0,2,0), (4,2,3,1), (0,0,0,2), (6,0,6,0),
   (0,1,0,2), (2,1,3,0), (3,0,1,2), (0,1,0,1), (5,1,4,0), (0,0,0,3),
   (2,2,2,1), (3,0,3,1), (0,2,0,3), (3,0,2,1), (1,2,2,0), (4,1,4,1),
   (0,4,0,2), (2,0,2,1), (1,0,0,1), (5,0,4,1), (6,1,2,0), (2,0,0,1),
   (5,0,5,0), (3,2,3,0), (0,3,0,0), (2,0,3,0), (0,0,0,4), (5,1,8,0),
   (2,3,4,0), (3,0,3,0), (0,3,0,1), (1,0,1,0), (6,0,7,0), (3,0,0,2),
   (3,3,6,0), (1,0,0,3), (5,1,5,0), (3,1,2,2), (4,0,9,0), (0,2,0,2),
   (7,0,7,0), (0,1,0,0), (2,3,2,3), (2,0,7,0), (4,0,4,0), (7,1,8,0),
   (3,0,0,1), (3,1,3,0), (5,0,6,0), (1,3,7,0), (8,0,8,0), (0,5,0,1),
   (6,1,6,0), (0,0,1,0), (4,0,5,0), (2,2,6,0), (4,0,1,2), (0,0,1,2),
   (6,0,0,3), (2,1,2,1), (5,2,4,0), (0,5,1,1), (1,5,0,2), (9,0,9,0),
   (0,6,0,2), (9,0,3,2), (8,0,9,0), (5,3,6,1)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 1048578 in
private theorem interval_bits :
    (mask selected 1024 >>> 2) % 2^1048574 = 2^1048574-1 := by
  decide +kernel

set_option exponentiation.threshold 1048578 in
theorem initial_interval (n : Nat) (lo : 2 ≤ n) (hi : n < 1048576) : Represents n := by
  apply mask_sound selected 1024
  exact SunBitset.covers_interval (L := 2) (k := 1048574) interval_bits n lo (by omega)

theorem scaled_interval (k n : Nat) (lo : 2 ≤ n) (hi : n < 1048576) :
    Represents (4^k*n) :=
  scale_four (initial_interval n lo hi) k

end SunFiniteMillion
