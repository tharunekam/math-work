import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1056 : band (children 9 256 240 1 65537 17) 48 16=true := by decide +kernel

theorem cert1061 : band (children 9 256 240 2 1 1) 16 1=true := by decide +kernel

theorem cert1066 : band (children 9 256 240 2 2 2) 0 5=true := by decide +kernel

theorem cert1067 : band (children 9 256 240 2 2 2) 5 2=true := by decide +kernel

theorem cert1071 : band (children 9 256 240 3 0 0) 2 1=true := by decide +kernel

theorem cert1073 : band (children 9 256 240 3 0 0) 3 1=true := by decide +kernel

#print axioms cert1056
#print axioms cert1061
#print axioms cert1066
#print axioms cert1067
#print axioms cert1071
#print axioms cert1073
end W51.SparseFour
