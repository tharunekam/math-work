import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem row_1_0_0 : check 1 0 0=true := by decide +kernel
theorem row_1_0_1 : check 1 0 1=true := by decide +kernel
theorem row_1_0_2 : check 1 0 2=true := by decide +kernel
theorem row_1_0_3 : check 1 0 3=true := by decide +kernel
theorem row_1_0_4 : check 1 0 4=true := by decide +kernel
theorem row_1_0_5 : check 1 0 5=true := by decide +kernel
theorem row_1_0_6 : check 1 0 6=true := by decide +kernel
theorem row_1_0_7 : check 1 0 7=true := by decide +kernel
#print axioms row_1_0_0
#print axioms row_1_0_1
#print axioms row_1_0_2
#print axioms row_1_0_3
#print axioms row_1_0_4
#print axioms row_1_0_5
#print axioms row_1_0_6
#print axioms row_1_0_7

end Erdos132.RegularFourteenEqualityTable
