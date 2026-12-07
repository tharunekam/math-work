import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0123 : band (roots 7 157) 34 14=true := by decide +kernel

theorem cert0124 : band (children 7 48 157 3 0 0) 0 7=true := by decide +kernel

theorem cert0125 : band (children 7 48 157 3 0 0) 7 12=true := by decide +kernel

theorem cert0130 : band (roots 7 157) 49 15=true := by decide +kernel

theorem cert0133 : band (children 7 64 157 3 0 0) 0 1=true := by decide +kernel

theorem cert0134 : band (children 7 64 157 2 2 2) 0 16=true := by decide +kernel

#print axioms cert0123
#print axioms cert0124
#print axioms cert0125
#print axioms cert0130
#print axioms cert0133
#print axioms cert0134
end W51.SparseFour
