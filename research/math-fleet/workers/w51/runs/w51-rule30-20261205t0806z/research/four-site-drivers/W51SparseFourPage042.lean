import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0610 : band (roots 9 240) 25 7=true := by decide +kernel

theorem cert0611 : band (children 9 32 240 2 1 1) 0 10=true := by decide +kernel

theorem cert0612 : band (children 9 32 240 2 1 1) 10 5=true := by decide +kernel

theorem cert0614 : band (children 9 32 240 2 1 1) 15 3=true := by decide +kernel

theorem cert0615 : band (children 9 32 240 2 1 1) 18 1=true := by decide +kernel

#print axioms cert0610
#print axioms cert0611
#print axioms cert0612
#print axioms cert0614
#print axioms cert0615
end W51.SparseFour
