import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0540 : band (children 9 8 240 1 140737488355332 48) 25 30=true := by decide +kernel

theorem cert0545 : band (children 9 8 240 2 4 3) 45 1=true := by decide +kernel

theorem cert0552 : band (children 9 8 240 2 8 4) 0 6=true := by decide +kernel

theorem cert0553 : band (children 9 8 240 2 8 4) 6 3=true := by decide +kernel

theorem cert0561 : band (roots 9 240) 9 3=true := by decide +kernel

theorem cert0562 : band (children 9 12 240 3 0 0) 0 4=true := by decide +kernel

#print axioms cert0540
#print axioms cert0545
#print axioms cert0552
#print axioms cert0553
#print axioms cert0561
#print axioms cert0562
end W51.SparseFour
