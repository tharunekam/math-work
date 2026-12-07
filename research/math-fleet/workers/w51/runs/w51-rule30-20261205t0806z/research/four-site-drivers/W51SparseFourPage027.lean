import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0399 : band (roots 8 196) 171 21=true := by decide +kernel

theorem cert0400 : band (children 8 192 196 3 0 0) 0 10=true := by decide +kernel

theorem cert0401 : band (children 8 192 196 3 0 0) 10 6=true := by decide +kernel

theorem cert0406 : band (roots 8 196) 193 22=true := by decide +kernel

theorem cert0407 : band (roots 8 196) 215 41=true := by decide +kernel

#print axioms cert0399
#print axioms cert0400
#print axioms cert0401
#print axioms cert0406
#print axioms cert0407
end W51.SparseFour
