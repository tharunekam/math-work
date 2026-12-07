import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0838 : band (children 9 128 240 2 4 3) 16 1=true := by decide +kernel

theorem cert0841 : band (children 9 128 240 2 4 3) 17 3=true := by decide +kernel

theorem cert0842 : band (children 9 128 240 2 4 3) 20 6=true := by decide +kernel

theorem cert0844 : band (children 9 128 240 2 4 3) 26 4=true := by decide +kernel

theorem cert0845 : band (children 9 128 240 2 4 3) 30 3=true := by decide +kernel

#print axioms cert0838
#print axioms cert0841
#print axioms cert0842
#print axioms cert0844
#print axioms cert0845
end W51.SparseFour
