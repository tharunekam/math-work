import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1094 : band (children 9 256 240 2 256 9) 12 5=true := by decide +kernel

theorem cert1095 : band (children 9 256 240 2 256 9) 17 1=true := by decide +kernel

theorem cert1106 : band (roots 9 240) 257 3=true := by decide +kernel

theorem cert1107 : band (roots 9 240) 260 1=true := by decide +kernel

theorem cert1109 : band (roots 9 240) 261 4=true := by decide +kernel

#print axioms cert1094
#print axioms cert1095
#print axioms cert1106
#print axioms cert1107
#print axioms cert1109
end W51.SparseFour
