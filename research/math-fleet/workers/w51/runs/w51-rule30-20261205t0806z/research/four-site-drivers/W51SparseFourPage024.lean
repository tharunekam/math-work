import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0357 : band (children 8 128 196 2 4 3) 10 3=true := by decide +kernel

theorem cert0362 : band (children 8 128 196 2 8 4) 0 7=true := by decide +kernel

theorem cert0363 : band (children 8 128 196 2 8 4) 7 5=true := by decide +kernel

theorem cert0367 : band (children 8 128 196 2 16 5) 0 8=true := by decide +kernel

theorem cert0368 : band (children 8 128 196 2 16 5) 8 3=true := by decide +kernel

#print axioms cert0357
#print axioms cert0362
#print axioms cert0363
#print axioms cert0367
#print axioms cert0368
end W51.SparseFour
