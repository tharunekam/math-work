import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0089 : band (children 7 16 157 2 1 1) 0 14=true := by decide +kernel

theorem cert0090 : band (children 7 16 157 2 1 1) 14 2=true := by decide +kernel

theorem cert0092 : band (children 7 16 157 2 1 1) 16 9=true := by decide +kernel

theorem cert0096 : band (children 7 16 157 3 0 0) 1 4=true := by decide +kernel

theorem cert0101 : band (roots 7 157) 17 7=true := by decide +kernel

#print axioms cert0089
#print axioms cert0090
#print axioms cert0092
#print axioms cert0096
#print axioms cert0101
end W51.SparseFour
