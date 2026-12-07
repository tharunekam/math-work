import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0421 : band (children 9 1 240 2 1 1) 25 9=true := by decide +kernel

theorem cert0424 : band (children 9 1 240 2 1 1) 34 4=true := by decide +kernel

theorem cert0425 : band (children 9 1 240 2 1 1) 38 1=true := by decide +kernel

theorem cert0427 : band (children 9 1 240 2 1 1) 39 1=true := by decide +kernel

theorem cert0429 : band (children 9 1 240 2 1 1) 40 8=true := by decide +kernel

#print axioms cert0421
#print axioms cert0424
#print axioms cert0425
#print axioms cert0427
#print axioms cert0429
end W51.SparseFour
