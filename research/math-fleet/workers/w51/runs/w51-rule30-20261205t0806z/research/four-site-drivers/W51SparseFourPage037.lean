import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0530 : band (children 9 8 240 2 4 3) 23 2=true := by decide +kernel

theorem cert0533 : band (children 9 8 240 2 4 3) 25 4=true := by decide +kernel

theorem cert0534 : band (children 9 8 240 2 4 3) 29 5=true := by decide +kernel

theorem cert0536 : band (children 9 8 240 2 4 3) 34 6=true := by decide +kernel

theorem cert0538 : band (children 9 8 240 2 4 3) 40 4=true := by decide +kernel

theorem cert0539 : band (children 9 8 240 1 140737488355332 48) 0 25=true := by decide +kernel

#print axioms cert0530
#print axioms cert0533
#print axioms cert0534
#print axioms cert0536
#print axioms cert0538
#print axioms cert0539
end W51.SparseFour
