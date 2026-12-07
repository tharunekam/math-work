import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0487 : band (children 9 4 240 3 0 0) 0 2=true := by decide +kernel

theorem cert0488 : band (children 9 4 240 2 4 3) 0 5=true := by decide +kernel

theorem cert0489 : band (children 9 4 240 2 4 3) 5 1=true := by decide +kernel

theorem cert0491 : band (children 9 4 240 2 4 3) 6 3=true := by decide +kernel

theorem cert0499 : band (roots 9 240) 5 1=true := by decide +kernel

theorem cert0500 : band (children 9 6 240 3 0 0) 0 6=true := by decide +kernel

#print axioms cert0487
#print axioms cert0488
#print axioms cert0489
#print axioms cert0491
#print axioms cert0499
#print axioms cert0500
end W51.SparseFour
