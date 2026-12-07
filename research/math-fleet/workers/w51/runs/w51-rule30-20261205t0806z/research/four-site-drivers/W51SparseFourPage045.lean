import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0643 : band (children 9 32 240 2 8 4) 0 1=true := by decide +kernel

theorem cert0644 : band (children 9 32 240 2 8 4) 1 1=true := by decide +kernel

theorem cert0650 : band (children 9 32 240 2 16 5) 0 11=true := by decide +kernel

theorem cert0651 : band (children 9 32 240 2 16 5) 11 2=true := by decide +kernel

theorem cert0653 : band (children 9 32 240 2 16 5) 13 10=true := by decide +kernel

#print axioms cert0643
#print axioms cert0644
#print axioms cert0650
#print axioms cert0651
#print axioms cert0653
end W51.SparseFour
