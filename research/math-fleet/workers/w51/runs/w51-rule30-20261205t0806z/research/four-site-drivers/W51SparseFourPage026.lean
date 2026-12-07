import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0390 : band (roots 8 196) 129 6=true := by decide +kernel

theorem cert0391 : band (roots 8 196) 135 2=true := by decide +kernel

theorem cert0393 : band (roots 8 196) 137 8=true := by decide +kernel

theorem cert0395 : band (roots 8 196) 145 16=true := by decide +kernel

theorem cert0396 : band (roots 8 196) 161 10=true := by decide +kernel

#print axioms cert0390
#print axioms cert0391
#print axioms cert0393
#print axioms cert0395
#print axioms cert0396
end W51.SparseFour
