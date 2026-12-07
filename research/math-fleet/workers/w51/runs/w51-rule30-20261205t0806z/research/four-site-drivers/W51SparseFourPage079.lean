import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1085 : band (children 9 256 240 3 0 0) 6 2=true := by decide +kernel

theorem cert1087 : band (children 9 256 240 2 256 9) 0 5=true := by decide +kernel

theorem cert1088 : band (children 9 256 240 2 256 9) 5 5=true := by decide +kernel

theorem cert1090 : band (children 9 256 240 2 256 9) 10 1=true := by decide +kernel

theorem cert1091 : band (children 9 256 240 2 256 9) 11 1=true := by decide +kernel

#print axioms cert1085
#print axioms cert1087
#print axioms cert1088
#print axioms cert1090
#print axioms cert1091
end W51.SparseFour
