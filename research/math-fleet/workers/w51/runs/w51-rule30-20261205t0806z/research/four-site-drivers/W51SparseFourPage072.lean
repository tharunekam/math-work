import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0987 : band (children 9 136 240 2 4 3) 0 26=true := by decide +kernel

theorem cert0988 : band (children 9 136 240 2 4 3) 26 20=true := by decide +kernel

theorem cert0993 : band (children 9 136 240 3 0 0) 3 1=true := by decide +kernel

theorem cert0998 : band (roots 9 240) 137 6=true := by decide +kernel

theorem cert1000 : band (roots 9 240) 143 5=true := by decide +kernel

theorem cert1001 : band (roots 9 240) 148 12=true := by decide +kernel

#print axioms cert0987
#print axioms cert0988
#print axioms cert0993
#print axioms cert0998
#print axioms cert1000
#print axioms cert1001
end W51.SparseFour
