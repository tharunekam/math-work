import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0829 : band (children 9 128 240 2 2 2) 1 14=true := by decide +kernel

theorem cert0834 : band (children 9 128 240 2 4 3) 0 3=true := by decide +kernel

theorem cert0835 : band (children 9 128 240 2 4 3) 3 7=true := by decide +kernel

theorem cert0837 : band (children 9 128 240 2 4 3) 10 6=true := by decide +kernel

#print axioms cert0829
#print axioms cert0834
#print axioms cert0835
#print axioms cert0837
end W51.SparseFour
