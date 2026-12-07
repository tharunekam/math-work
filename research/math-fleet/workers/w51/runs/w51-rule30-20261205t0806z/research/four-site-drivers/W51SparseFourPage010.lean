import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0147 : band (children 7 64 157 3 0 0) 6 1=true := by decide +kernel

theorem cert0153 : band (roots 7 157) 65 8=true := by decide +kernel

theorem cert0154 : band (roots 7 157) 73 23=true := by decide +kernel

theorem cert0156 : band (children 7 96 157 3 0 0) 0 11=true := by decide +kernel

#print axioms cert0147
#print axioms cert0153
#print axioms cert0154
#print axioms cert0156
end W51.SparseFour
