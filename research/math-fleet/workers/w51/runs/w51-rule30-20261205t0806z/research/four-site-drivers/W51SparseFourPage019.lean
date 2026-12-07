import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0276 : band (children 8 32 196 2 16 5) 5 4=true := by decide +kernel

theorem cert0282 : band (children 8 32 196 3 0 0) 5 1=true := by decide +kernel

theorem cert0287 : band (roots 8 196) 33 3=true := by decide +kernel

theorem cert0288 : band (roots 8 196) 36 5=true := by decide +kernel

theorem cert0293 : band (roots 8 196) 41 7=true := by decide +kernel

theorem cert0294 : band (children 8 48 196 3 0 0) 0 7=true := by decide +kernel

#print axioms cert0276
#print axioms cert0282
#print axioms cert0287
#print axioms cert0288
#print axioms cert0293
#print axioms cert0294
end W51.SparseFour
