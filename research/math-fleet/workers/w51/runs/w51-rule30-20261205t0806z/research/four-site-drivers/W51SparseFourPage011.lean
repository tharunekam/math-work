import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0157 : band (children 7 96 157 3 0 0) 11 9=true := by decide +kernel

theorem cert0162 : band (roots 7 157) 97 31=true := by decide +kernel

theorem cert0166 : band (children 8 1 196 2 1 1) 0 9=true := by decide +kernel

theorem cert0167 : band (children 8 1 196 2 1 1) 9 2=true := by decide +kernel

theorem cert0169 : band (children 8 1 196 2 1 1) 11 5=true := by decide +kernel

#print axioms cert0157
#print axioms cert0162
#print axioms cert0166
#print axioms cert0167
#print axioms cert0169
end W51.SparseFour
