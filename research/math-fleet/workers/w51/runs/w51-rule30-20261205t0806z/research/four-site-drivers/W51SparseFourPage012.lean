import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0175 : band (children 8 2 196 2 1 1) 0 11=true := by decide +kernel

theorem cert0176 : band (children 8 2 196 2 1 1) 11 6=true := by decide +kernel

theorem cert0180 : band (children 8 2 196 3 0 0) 1 1=true := by decide +kernel

theorem cert0185 : band (roots 8 196) 3 1=true := by decide +kernel

theorem cert0186 : band (children 8 4 196 3 0 0) 0 2=true := by decide +kernel

#print axioms cert0175
#print axioms cert0176
#print axioms cert0180
#print axioms cert0185
#print axioms cert0186
end W51.SparseFour
