import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0233 : band (children 8 12 196 3 0 0) 2 5=true := by decide +kernel

theorem cert0235 : band (children 8 12 196 3 0 0) 7 4=true := by decide +kernel

theorem cert0236 : band (children 8 12 196 3 0 0) 11 1=true := by decide +kernel

theorem cert0242 : band (roots 8 196) 13 3=true := by decide +kernel

theorem cert0244 : band (children 8 16 196 2 1 1) 0 9=true := by decide +kernel

theorem cert0245 : band (children 8 16 196 2 1 1) 9 3=true := by decide +kernel

theorem cert0249 : band (children 8 16 196 2 2 2) 0 7=true := by decide +kernel

#print axioms cert0233
#print axioms cert0235
#print axioms cert0236
#print axioms cert0242
#print axioms cert0244
#print axioms cert0245
#print axioms cert0249
end W51.SparseFour
