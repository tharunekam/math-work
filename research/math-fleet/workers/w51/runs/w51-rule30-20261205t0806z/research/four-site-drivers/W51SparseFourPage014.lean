import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0207 : band (children 8 8 196 2 1 1) 14 5=true := by decide +kernel

theorem cert0211 : band (children 8 8 196 3 0 0) 1 1=true := by decide +kernel

theorem cert0212 : band (children 8 8 196 3 0 0) 2 1=true := by decide +kernel

theorem cert0215 : band (children 8 8 196 2 8 4) 0 10=true := by decide +kernel

theorem cert0216 : band (children 8 8 196 2 8 4) 10 5=true := by decide +kernel

#print axioms cert0207
#print axioms cert0211
#print axioms cert0212
#print axioms cert0215
#print axioms cert0216
end W51.SparseFour
