import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary15121
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[456]? = some 15121 ∧
    ordinaryCells[456]? = some 0x3c7d001deadf7df5ff7bbf7beefbfd47f5ff7fdddfbeefbbeff57fdff7fdbf6fbd5d4683b627a00027a0ed13d1ff4013d63aff7fd1ff5f5a9f5ffa009eebfd7fd6affffbfffea8df5f57683b5b475bdbdebbbdf7bead1c6fb6d6beaed2f := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 15121 0x3c7d001deadf7df5ff7bbf7beefbfd47f5ff7fdddfbeefbbeff57fdff7fdbf6fbd5d4683b627a00027a0ed13d1ff4013d63aff7fd1ff5f5a9f5ffa009eebfd7fd6affffbfffea8df5f57683b5b475bdbdebbbdf7bead1c6fb6d6beaed2f = true := by decide +kernel

theorem closed : (searchMode 15121 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary15121
