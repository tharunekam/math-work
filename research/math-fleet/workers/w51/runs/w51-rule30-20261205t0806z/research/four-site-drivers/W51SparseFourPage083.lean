import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1131 : band (children 9 384 240 3 0 0) 11 3=true := by decide +kernel

theorem cert1133 : band (children 9 384 240 3 0 0) 14 3=true := by decide +kernel

theorem cert1138 : band (roots 9 240) 385 12=true := by decide +kernel

theorem cert1139 : band (roots 9 240) 397 24=true := by decide +kernel

#print axioms cert1131
#print axioms cert1133
#print axioms cert1138
#print axioms cert1139
end W51.SparseFour
