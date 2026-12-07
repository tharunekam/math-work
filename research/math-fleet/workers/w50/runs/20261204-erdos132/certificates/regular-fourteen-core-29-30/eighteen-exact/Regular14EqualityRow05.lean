import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem row_0_5_0 : check 0 5 0=true := by decide +kernel
theorem row_0_5_1 : check 0 5 1=true := by decide +kernel
theorem row_0_5_2 : check 0 5 2=true := by decide +kernel
theorem row_0_5_3 : check 0 5 3=true := by decide +kernel
theorem row_0_5_4 : check 0 5 4=true := by decide +kernel
theorem row_0_5_5 : check 0 5 5=true := by decide +kernel
theorem row_0_5_6 : check 0 5 6=true := by decide +kernel
theorem row_0_5_7 : check 0 5 7=true := by decide +kernel
#print axioms row_0_5_0
#print axioms row_0_5_1
#print axioms row_0_5_2
#print axioms row_0_5_3
#print axioms row_0_5_4
#print axioms row_0_5_5
#print axioms row_0_5_6
#print axioms row_0_5_7

end Erdos132.RegularFourteenEqualityTable
