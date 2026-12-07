import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem row_0_1_0 : check 0 1 0=true := by decide +kernel
theorem row_0_1_1 : check 0 1 1=true := by decide +kernel
theorem row_0_1_2 : check 0 1 2=true := by decide +kernel
theorem row_0_1_3 : check 0 1 3=true := by decide +kernel
theorem row_0_1_4 : check 0 1 4=true := by decide +kernel
theorem row_0_1_5 : check 0 1 5=true := by decide +kernel
theorem row_0_1_6 : check 0 1 6=true := by decide +kernel
theorem row_0_1_7 : check 0 1 7=true := by decide +kernel
#print axioms row_0_1_0
#print axioms row_0_1_1
#print axioms row_0_1_2
#print axioms row_0_1_3
#print axioms row_0_1_4
#print axioms row_0_1_5
#print axioms row_0_1_6
#print axioms row_0_1_7

end Erdos132.RegularFourteenEqualityTable
