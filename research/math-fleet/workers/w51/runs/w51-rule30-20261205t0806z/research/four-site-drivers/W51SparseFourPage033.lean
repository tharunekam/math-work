import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0468 : band (children 9 2 240 3 0 0) 0 1=true := by decide +kernel

theorem cert0469 : band (children 9 2 240 2 2 2) 0 7=true := by decide +kernel

theorem cert0470 : band (children 9 2 240 2 2 2) 7 1=true := by decide +kernel

theorem cert0472 : band (children 9 2 240 2 2 2) 8 1=true := by decide +kernel

theorem cert0479 : band (children 9 3 240 3 0 0) 0 4=true := by decide +kernel

theorem cert0480 : band (children 9 3 240 3 0 0) 4 1=true := by decide +kernel

theorem cert0482 : band (children 9 3 240 3 0 0) 5 5=true := by decide +kernel

#print axioms cert0468
#print axioms cert0469
#print axioms cert0470
#print axioms cert0472
#print axioms cert0479
#print axioms cert0480
#print axioms cert0482
end W51.SparseFour
