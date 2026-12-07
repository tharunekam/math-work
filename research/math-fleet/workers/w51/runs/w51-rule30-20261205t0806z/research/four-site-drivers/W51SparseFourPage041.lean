import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0590 : band (children 9 16 240 2 16 5) 0 5=true := by decide +kernel

theorem cert0591 : band (children 9 16 240 2 16 5) 5 4=true := by decide +kernel

theorem cert0600 : band (roots 9 240) 17 7=true := by decide +kernel

theorem cert0601 : band (children 9 24 240 3 0 0) 0 9=true := by decide +kernel

theorem cert0602 : band (children 9 24 240 3 0 0) 9 4=true := by decide +kernel

#print axioms cert0590
#print axioms cert0591
#print axioms cert0600
#print axioms cert0601
#print axioms cert0602
end W51.SparseFour
