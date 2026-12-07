import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1074 : band (children 9 256 240 3 0 0) 4 1=true := by decide +kernel

theorem cert1078 : band (children 9 256 240 2 32 6) 0 10=true := by decide +kernel

theorem cert1079 : band (children 9 256 240 2 32 6) 10 3=true := by decide +kernel

theorem cert1081 : band (children 9 256 240 2 32 6) 13 8=true := by decide +kernel

#print axioms cert1074
#print axioms cert1078
#print axioms cert1079
#print axioms cert1081
end W51.SparseFour
