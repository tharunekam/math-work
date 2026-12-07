import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0102 : band (children 7 24 157 3 0 0) 0 13=true := by decide +kernel

theorem cert0103 : band (children 7 24 157 3 0 0) 13 5=true := by decide +kernel

theorem cert0108 : band (roots 7 157) 25 4=true := by decide +kernel

theorem cert0112 : band (roots 7 157) 29 3=true := by decide +kernel

theorem cert0113 : band (children 7 32 157 3 0 0) 0 3=true := by decide +kernel

theorem cert0114 : band (children 7 32 157 3 0 0) 3 2=true := by decide +kernel

theorem cert0116 : band (children 7 32 157 3 0 0) 5 1=true := by decide +kernel

theorem cert0121 : band (roots 7 157) 33 1=true := by decide +kernel

#print axioms cert0102
#print axioms cert0103
#print axioms cert0108
#print axioms cert0112
#print axioms cert0113
#print axioms cert0114
#print axioms cert0116
#print axioms cert0121
end W51.SparseFour
