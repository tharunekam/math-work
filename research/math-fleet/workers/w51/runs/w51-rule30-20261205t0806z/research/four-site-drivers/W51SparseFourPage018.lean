import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0268 : band (roots 8 196) 17 7=true := by decide +kernel

theorem cert0269 : band (roots 8 196) 24 8=true := by decide +kernel

theorem cert0271 : band (children 8 32 196 3 0 0) 0 1=true := by decide +kernel

theorem cert0272 : band (children 8 32 196 3 0 0) 1 2=true := by decide +kernel

theorem cert0274 : band (children 8 32 196 3 0 0) 3 1=true := by decide +kernel

theorem cert0275 : band (children 8 32 196 2 16 5) 0 5=true := by decide +kernel

#print axioms cert0268
#print axioms cert0269
#print axioms cert0271
#print axioms cert0272
#print axioms cert0274
#print axioms cert0275
end W51.SparseFour
