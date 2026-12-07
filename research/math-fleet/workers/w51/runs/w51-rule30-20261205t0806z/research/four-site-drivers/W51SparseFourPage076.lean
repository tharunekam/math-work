import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1045 : band (children 9 256 240 1 3 2) 0 40=true := by decide +kernel

theorem cert1046 : band (children 9 256 240 1 3 2) 40 39=true := by decide +kernel

theorem cert1050 : band (children 9 256 240 2 1 1) 1 2=true := by decide +kernel

theorem cert1052 : band (children 9 256 240 2 1 1) 3 6=true := by decide +kernel

theorem cert1054 : band (children 9 256 240 2 1 1) 9 6=true := by decide +kernel

theorem cert1055 : band (children 9 256 240 1 65537 17) 0 48=true := by decide +kernel

#print axioms cert1045
#print axioms cert1046
#print axioms cert1050
#print axioms cert1052
#print axioms cert1054
#print axioms cert1055
end W51.SparseFour
