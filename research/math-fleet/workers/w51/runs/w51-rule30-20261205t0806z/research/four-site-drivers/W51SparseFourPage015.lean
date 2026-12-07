import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0218 : band (children 8 8 196 2 8 4) 15 6=true := by decide +kernel

theorem cert0220 : band (children 8 8 196 2 8 4) 21 6=true := by decide +kernel

theorem cert0221 : band (children 8 8 196 2 8 4) 27 5=true := by decide +kernel

theorem cert0231 : band (roots 8 196) 9 3=true := by decide +kernel

theorem cert0232 : band (children 8 12 196 3 0 0) 0 2=true := by decide +kernel

#print axioms cert0218
#print axioms cert0220
#print axioms cert0221
#print axioms cert0231
#print axioms cert0232
end W51.SparseFour
