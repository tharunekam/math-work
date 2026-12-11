import PureNumericDefault

namespace E1052H3Ced9.Remaining.Ordinary23021
open WitegForest WitegNumericInstructions WitegRejectedCover

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem position : ordinaryRows[770]? = some 23021 ∧
    ordinaryCells[770]? = some 0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
theorem accepted : test .ordinary 23021 0xfeda00f5fbf57ef57f7ab7fd5fafeae03feb77d134ebdaffbfffeabb6bb7fd6dbdfbfbffefebffed407df576b6dd75d6bab6dd7768eb68c07db68f5fadb6fd6fadbead3adeb471dd5aeff56bb76ed6edbefebfb7783affabdfb68360ebd06f5fd5fff7ffedbeddbdefab476d01bef6d75f6c7b5d6eaeadd32 = true := by decide +kernel

theorem closed : (searchMode 23021 53 .ordinary).unresolved = 0 :=
  single _ _ _ accepted

end E1052H3Ced9.Remaining.Ordinary23021
