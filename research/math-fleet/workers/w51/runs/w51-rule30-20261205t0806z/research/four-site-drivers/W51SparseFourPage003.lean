import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0044 : band (children 6 32 128 3 0 0) 0 3=true := by decide +kernel

theorem cert0045 : band (children 6 32 128 3 0 0) 3 3=true := by decide +kernel

theorem cert0050 : band (roots 6 128) 33 16=true := by decide +kernel

theorem cert0051 : band (roots 6 128) 49 15=true := by decide +kernel

theorem cert0055 : band (roots 7 157) 1 1=true := by decide +kernel

theorem cert0056 : band (children 7 2 157 3 0 0) 0 1=true := by decide +kernel

#print axioms cert0044
#print axioms cert0045
#print axioms cert0050
#print axioms cert0051
#print axioms cert0055
#print axioms cert0056
end W51.SparseFour
