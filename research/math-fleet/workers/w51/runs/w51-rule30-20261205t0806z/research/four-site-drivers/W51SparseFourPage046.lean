import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0655 : band (children 9 32 240 2 16 5) 23 4=true := by decide +kernel

theorem cert0656 : band (children 9 32 240 2 16 5) 27 4=true := by decide +kernel

theorem cert0658 : band (children 9 32 240 2 16 5) 31 2=true := by decide +kernel

theorem cert0661 : band (children 9 32 240 2 16 5) 33 8=true := by decide +kernel

theorem cert0662 : band (children 9 32 240 2 16 5) 41 2=true := by decide +kernel

#print axioms cert0655
#print axioms cert0656
#print axioms cert0658
#print axioms cert0661
#print axioms cert0662
end W51.SparseFour
