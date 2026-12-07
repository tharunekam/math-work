import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0746 : band (roots 9 240) 49 15=true := by decide +kernel

theorem cert0748 : band (children 9 64 240 3 0 0) 0 1=true := by decide +kernel

theorem cert0749 : band (children 9 64 240 2 2 2) 0 7=true := by decide +kernel

theorem cert0750 : band (children 9 64 240 2 2 2) 7 2=true := by decide +kernel

theorem cert0752 : band (children 9 64 240 2 2 2) 9 5=true := by decide +kernel

#print axioms cert0746
#print axioms cert0748
#print axioms cert0749
#print axioms cert0750
#print axioms cert0752
end W51.SparseFour
