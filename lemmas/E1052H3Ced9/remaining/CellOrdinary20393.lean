import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary20393
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[666]? = some 20393 ∧
    ordinaryCells[666]? = some 0xfedae003efabb5bd41fd7d6bfed5bbeaeed7d6b7d5ebea3daeb77507401831b7fd7fdab7a8f6d01f55bac6dbabbd47f5ad01b83d75d63fab76ebbd5e9efdababb76003d07afbea36eafb5defebfbfaef76f7bead1db5dedbab5b30 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 20393 0xfedae003efabb5bd41fd7d6bfed5bbeaeed7d6b7d5ebea3daeb77507401831b7fd7fdab7a8f6d01f55bac6dbabbd47f5ad01b83d75d63fab76ebbd5e9efdababb76003d07afbea36eafb5defebfbfaef76f7bead1db5dedbab5b30 = true := by decide +kernel

theorem closed : (searchMode 20393 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary20393
