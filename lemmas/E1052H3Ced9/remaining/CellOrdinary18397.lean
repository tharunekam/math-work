import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary18397
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[583]? = some 18397 ∧
    ordinaryCells[583]? = some 0x7bdafb5803fbfabedadbd5ddd5fff6adbed1db5db4075b46c007501dabb7580eaeb075d6e03abac1daeb706eb4ddbb0603bd5d75bab075bad707583ac75775aded5b5aeebbad8eb5bbefdffbfffd46d7bd5eedff680000eb401d68ed75f7d5debaf7af7bbb7fdbec6efbbdf575007b5f6bfdb757d5aed34 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 18397 0x7bdafb5803fbfabedadbd5ddd5fff6adbed1db5db4075b46c007501dabb7580eaeb075d6e03abac1daeb706eb4ddbb0603bd5d75bab075bad707583ac75775aded5b5aeebbad8eb5bbefdffbfffd46d7bd5eedff680000eb401d68ed75f7d5debaf7af7bbb7fdbec6efbbdf575007b5f6bfdb757d5aed34 = true := by decide +kernel

theorem closed : (searchMode 18397 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary18397
