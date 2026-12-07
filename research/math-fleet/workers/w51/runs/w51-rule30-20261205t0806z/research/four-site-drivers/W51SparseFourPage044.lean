import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0627 : band (children 9 32 240 2 1 1) 43 4=true := by decide +kernel

theorem cert0628 : band (children 9 32 240 2 1 1) 47 3=true := by decide +kernel

theorem cert0634 : band (children 9 32 240 3 0 0) 1 1=true := by decide +kernel

theorem cert0635 : band (children 9 32 240 2 4 3) 0 1=true := by decide +kernel

theorem cert0636 : band (children 9 32 240 2 4 3) 1 1=true := by decide +kernel

theorem cert0638 : band (children 9 32 240 2 4 3) 2 1=true := by decide +kernel

#print axioms cert0627
#print axioms cert0628
#print axioms cert0634
#print axioms cert0635
#print axioms cert0636
#print axioms cert0638
end W51.SparseFour
