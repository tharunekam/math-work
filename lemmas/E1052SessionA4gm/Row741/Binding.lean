import PureNumericDefault

/-! Exact original literal and registered-table position for row741.
Original certificate authorship is unchanged; replay sess-20261214-0603-a4gm. -/
namespace E1052SessionA4gm.Row741

open WitegForest WitegNumericInstructions WitegRejectedCover

def cell : Nat := 0x3fbfbb5f6b00776bb7beafb6befad1aeb1d6d1ed63d6d6ed47d41ff6ac1ff6adebdb6fdab7affbfeabbabaeddb5adf5f5075da000306375f57befbf7abada3ac00060c6eb7befbf7ab41d7d6d77a8031ba36ffb56bef77bfed5bdf563776fab7daebad76f6d76f1d1fab5d6eaddafabbfd5b8ddbc71d6eb76b756ed7d5f56dbeff6800818df5d7d5debaf7aedefab077beaebbdadf7f77f6dfff7fb7d83777bbdf56836dda3b5ddb7edbab5b2f

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[589]? = some 18481 ∧
    ordinaryCells[589]? = some cell := by decide +kernel

end E1052SessionA4gm.Row741
