import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1121 : band (roots 9 240) 318 3=true := by decide +kernel

theorem cert1123 : band (roots 9 240) 321 3=true := by decide +kernel

theorem cert1127 : band (roots 9 240) 324 29=true := by decide +kernel

theorem cert1128 : band (roots 9 240) 353 31=true := by decide +kernel

theorem cert1130 : band (children 9 384 240 3 0 0) 0 11=true := by decide +kernel

#print axioms cert1121
#print axioms cert1123
#print axioms cert1127
#print axioms cert1128
#print axioms cert1130
end W51.SparseFour
