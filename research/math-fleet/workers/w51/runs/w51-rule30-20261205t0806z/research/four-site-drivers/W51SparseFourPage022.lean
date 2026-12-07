import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0327 : band (children 8 64 196 2 64 7) 1 7=true := by decide +kernel

theorem cert0336 : band (roots 8 196) 65 6=true := by decide +kernel

theorem cert0337 : band (roots 8 196) 71 10=true := by decide +kernel

theorem cert0339 : band (roots 8 196) 81 15=true := by decide +kernel

theorem cert0340 : band (children 8 96 196 3 0 0) 0 9=true := by decide +kernel

#print axioms cert0327
#print axioms cert0336
#print axioms cert0337
#print axioms cert0339
#print axioms cert0340
end W51.SparseFour
