import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0310 : band (children 8 64 196 2 2 2) 6 7=true := by decide +kernel

theorem cert0315 : band (children 8 64 196 2 4 3) 0 10=true := by decide +kernel

theorem cert0316 : band (children 8 64 196 2 4 3) 10 2=true := by decide +kernel

theorem cert0321 : band (children 8 64 196 3 0 0) 3 3=true := by decide +kernel

theorem cert0322 : band (children 8 64 196 1 192 8) 0 49=true := by decide +kernel

theorem cert0323 : band (children 8 64 196 1 192 8) 49 14=true := by decide +kernel

#print axioms cert0310
#print axioms cert0315
#print axioms cert0316
#print axioms cert0321
#print axioms cert0322
#print axioms cert0323
end W51.SparseFour
