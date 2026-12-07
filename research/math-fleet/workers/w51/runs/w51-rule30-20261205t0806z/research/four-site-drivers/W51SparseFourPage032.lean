import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0452 : band (children 9 1 240 2 1 1) 76 1=true := by decide +kernel

theorem cert0454 : band (children 9 1 240 2 1 1) 77 1=true := by decide +kernel

theorem cert0456 : band (children 9 1 240 2 1 1) 78 1=true := by decide +kernel

theorem cert0457 : band (children 9 1 240 2 1 1) 79 1=true := by decide +kernel

theorem cert0459 : band (children 9 1 240 2 1 1) 80 1=true := by decide +kernel

#print axioms cert0452
#print axioms cert0454
#print axioms cert0456
#print axioms cert0457
#print axioms cert0459
end W51.SparseFour
