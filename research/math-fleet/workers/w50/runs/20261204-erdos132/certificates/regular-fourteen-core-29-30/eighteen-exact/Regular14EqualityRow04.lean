import Regular14EqualityTable

namespace Erdos132.RegularFourteenEqualityTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem row_0_4_0 : check 0 4 0=true := by decide +kernel
theorem row_0_4_1 : check 0 4 1=true := by decide +kernel
theorem row_0_4_2 : check 0 4 2=true := by decide +kernel
theorem row_0_4_3 : check 0 4 3=true := by decide +kernel
theorem row_0_4_4 : check 0 4 4=true := by decide +kernel
theorem row_0_4_5 : check 0 4 5=true := by decide +kernel
theorem row_0_4_6 : check 0 4 6=true := by decide +kernel
theorem row_0_4_7 : check 0 4 7=true := by decide +kernel
#print axioms row_0_4_0
#print axioms row_0_4_1
#print axioms row_0_4_2
#print axioms row_0_4_3
#print axioms row_0_4_4
#print axioms row_0_4_5
#print axioms row_0_4_6
#print axioms row_0_4_7

end Erdos132.RegularFourteenEqualityTable
