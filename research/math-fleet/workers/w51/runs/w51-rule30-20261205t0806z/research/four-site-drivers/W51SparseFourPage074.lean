import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1019 : band (children 9 192 240 2 1 1) 0 28=true := by decide +kernel

theorem cert1020 : band (children 9 192 240 2 1 1) 28 15=true := by decide +kernel

theorem cert1024 : band (children 9 192 240 3 0 0) 1 4=true := by decide +kernel

theorem cert1025 : band (children 9 192 240 3 0 0) 5 1=true := by decide +kernel

theorem cert1028 : band (children 9 192 240 3 0 0) 6 4=true := by decide +kernel

#print axioms cert1019
#print axioms cert1020
#print axioms cert1024
#print axioms cert1025
#print axioms cert1028
end W51.SparseFour
