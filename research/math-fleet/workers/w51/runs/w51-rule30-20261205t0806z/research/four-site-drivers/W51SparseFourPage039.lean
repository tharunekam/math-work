import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0563 : band (children 9 12 240 3 0 0) 4 1=true := by decide +kernel

theorem cert0565 : band (children 9 12 240 3 0 0) 5 2=true := by decide +kernel

theorem cert0567 : band (children 9 12 240 3 0 0) 7 5=true := by decide +kernel

theorem cert0572 : band (roots 9 240) 13 3=true := by decide +kernel

theorem cert0574 : band (children 9 16 240 2 1 1) 0 8=true := by decide +kernel

#print axioms cert0563
#print axioms cert0565
#print axioms cert0567
#print axioms cert0572
#print axioms cert0574
end W51.SparseFour
