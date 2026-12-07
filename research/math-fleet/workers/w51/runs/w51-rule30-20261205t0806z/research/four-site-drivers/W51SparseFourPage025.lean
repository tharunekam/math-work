import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0374 : band (children 8 128 196 3 0 0) 5 1=true := by decide +kernel

theorem cert0375 : band (children 8 128 196 2 64 7) 0 8=true := by decide +kernel

theorem cert0376 : band (children 8 128 196 2 64 7) 8 5=true := by decide +kernel

theorem cert0378 : band (children 8 128 196 2 64 7) 13 12=true := by decide +kernel

theorem cert0383 : band (children 8 128 196 3 0 0) 7 1=true := by decide +kernel

#print axioms cert0374
#print axioms cert0375
#print axioms cert0376
#print axioms cert0378
#print axioms cert0383
end W51.SparseFour
