import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0250 : band (children 8 16 196 2 2 2) 7 1=true := by decide +kernel

theorem cert0252 : band (children 8 16 196 2 2 2) 8 3=true := by decide +kernel

theorem cert0257 : band (children 8 16 196 3 0 0) 2 2=true := by decide +kernel

theorem cert0258 : band (children 8 16 196 2 16 5) 0 4=true := by decide +kernel

theorem cert0259 : band (children 8 16 196 2 16 5) 4 4=true := by decide +kernel

#print axioms cert0250
#print axioms cert0252
#print axioms cert0257
#print axioms cert0258
#print axioms cert0259
end W51.SparseFour
