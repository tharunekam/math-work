import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0187 : band (children 8 4 196 2 4 3) 0 2=true := by decide +kernel

theorem cert0188 : band (children 8 4 196 2 4 3) 2 6=true := by decide +kernel

theorem cert0196 : band (roots 8 196) 5 1=true := by decide +kernel

theorem cert0197 : band (children 8 6 196 3 0 0) 0 6=true := by decide +kernel

theorem cert0198 : band (children 8 6 196 3 0 0) 6 5=true := by decide +kernel

theorem cert0205 : band (roots 8 196) 7 1=true := by decide +kernel

theorem cert0206 : band (children 8 8 196 2 1 1) 0 14=true := by decide +kernel

#print axioms cert0187
#print axioms cert0188
#print axioms cert0196
#print axioms cert0197
#print axioms cert0198
#print axioms cert0205
#print axioms cert0206
end W51.SparseFour
