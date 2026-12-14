import PureNumericDefault

/-! Exact original literal and registered-table position for row702.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row702

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x3ed6c0075d1da06fda3adebdaffabbd41efbed77aa3affab6f7f7fbfdbea00fbfea00edefa8fbeaeb6800f41e8deaf5ff6add7fd5f5affffaf56eaf5ed00001bd7dbabb5b5b1debeef683ed76b7d75d63b6eadd75ddaebd6faf5ef55f7d41feffaebaed751babaf76ffb5ed75ddbdebdeedff6fb1daf5d7af5ebd6ebd7beef7d5d476b1e8fb5ff6dd5f56ed31

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[403]? = some 13697 ∧
    ordinaryCells[403]? = some cell := by decide +kernel

end E1052SessionA4gm.Row702
