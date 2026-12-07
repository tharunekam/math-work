import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem row_0_3_0 : check 0 3 0=true := by decide +kernel
theorem row_0_3_1 : check 0 3 1=true := by decide +kernel
theorem row_0_3_2 : check 0 3 2=true := by decide +kernel
theorem row_0_3_3 : check 0 3 3=true := by decide +kernel
theorem row_0_3_4 : check 0 3 4=true := by decide +kernel
theorem row_0_3_5 : check 0 3 5=true := by decide +kernel
theorem row_0_3_6 : check 0 3 6=true := by decide +kernel
theorem row_0_3_7 : check 0 3 7=true := by decide +kernel
#print axioms row_0_3_0
#print axioms row_0_3_1
#print axioms row_0_3_2
#print axioms row_0_3_3
#print axioms row_0_3_4
#print axioms row_0_3_5
#print axioms row_0_3_6
#print axioms row_0_3_7

end Erdos132.RegularFourteenEqualityTable
