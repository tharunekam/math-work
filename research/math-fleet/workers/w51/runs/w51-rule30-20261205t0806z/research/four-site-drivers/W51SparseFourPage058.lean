import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0815 : band (children 9 128 240 1 5 3) 52 25=true := by decide +kernel

theorem cert0820 : band (children 9 128 240 2 1 1) 2 5=true := by decide +kernel

theorem cert0824 : band (children 9 128 240 1 6 3) 0 52=true := by decide +kernel

theorem cert0825 : band (children 9 128 240 1 6 3) 52 25=true := by decide +kernel

#print axioms cert0815
#print axioms cert0820
#print axioms cert0824
#print axioms cert0825
end W51.SparseFour
