import PureNumericDefault

namespace E1052H3Ced9.Remaining.SixHoles19477
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : sixHoleRows[58]? = some 19477 ∧
    sixHolesCells[58]? = some 0x1ef6bed60036d60275dd5b7fbed01eb001f56d76bbaf6e8eddf5adeffbedff7ab401eb1d5e80003a00ea3a31d689effaffffbfffeeadd63b6bb407dada36087dbab683fffdbfed68ff5ffff6adffb6eadb7d5d776ffb406ee8d689effbed6f5f68eb7477d6d7daf7af7bbdb7fdbec7577ddefaba803dafbeaff6dd5f56ed36 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .sixHoles 19477 0x1ef6bed60036d60275dd5b7fbed01eb001f56d76bbaf6e8eddf5adeffbedff7ab401eb1d5e80003a00ea3a31d689effaffffbfffeeadd63b6bb407dada36087dbab683fffdbfed68ff5ffff6adffb6eadb7d5d776ffb406ee8d689effbed6f5f68eb7477d6d7daf7af7bbdb7fdbec7577ddefaba803dafbeaff6dd5f56ed36 = true := by decide +kernel

theorem closed : (searchMode 19477 53 .sixHoles).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.SixHoles19477
