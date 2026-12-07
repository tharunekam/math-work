import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0075 : band (children 7 8 157 3 0 0) 0 2=true := by decide +kernel

theorem cert0076 : band (children 7 8 157 3 0 0) 2 1=true := by decide +kernel

theorem cert0078 : band (children 7 8 157 2 8 4) 0 9=true := by decide +kernel

theorem cert0079 : band (children 7 8 157 2 8 4) 9 5=true := by decide +kernel

theorem cert0088 : band (roots 7 157) 9 7=true := by decide +kernel

#print axioms cert0075
#print axioms cert0076
#print axioms cert0078
#print axioms cert0079
#print axioms cert0088
end W51.SparseFour
