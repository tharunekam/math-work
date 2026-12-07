import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1029 : band (children 9 192 240 3 0 0) 10 2=true := by decide +kernel

theorem cert1031 : band (children 9 192 240 3 0 0) 12 4=true := by decide +kernel

theorem cert1037 : band (roots 9 240) 193 8=true := by decide +kernel

theorem cert1038 : band (roots 9 240) 201 16=true := by decide +kernel

theorem cert1040 : band (roots 9 240) 217 33=true := by decide +kernel

theorem cert1044 : band (roots 9 240) 250 6=true := by decide +kernel

#print axioms cert1029
#print axioms cert1031
#print axioms cert1037
#print axioms cert1038
#print axioms cert1040
#print axioms cert1044
end W51.SparseFour
