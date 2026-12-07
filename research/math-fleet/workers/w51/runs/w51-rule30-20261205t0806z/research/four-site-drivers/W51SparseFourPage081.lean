import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1111 : band (roots 9 240) 265 7=true := by decide +kernel

theorem cert1112 : band (roots 9 240) 272 1=true := by decide +kernel

theorem cert1115 : band (roots 9 240) 273 12=true := by decide +kernel

theorem cert1116 : band (roots 9 240) 285 4=true := by decide +kernel

theorem cert1118 : band (roots 9 240) 289 6=true := by decide +kernel

theorem cert1120 : band (roots 9 240) 295 23=true := by decide +kernel

#print axioms cert1111
#print axioms cert1112
#print axioms cert1115
#print axioms cert1116
#print axioms cert1118
#print axioms cert1120
end W51.SparseFour
