import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1141 : band (roots 9 240) 421 30=true := by decide +kernel

theorem cert1142 : band (roots 9 240) 451 61=true := by decide +kernel

#print axioms cert1141
#print axioms cert1142
end W51.SparseFour
