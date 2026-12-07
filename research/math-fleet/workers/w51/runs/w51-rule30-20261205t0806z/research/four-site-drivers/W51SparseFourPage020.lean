import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0295 : band (children 8 48 196 3 0 0) 7 7=true := by decide +kernel

theorem cert0300 : band (roots 8 196) 49 15=true := by decide +kernel

theorem cert0302 : band (children 8 64 196 3 0 0) 0 1=true := by decide +kernel

theorem cert0303 : band (children 8 64 196 2 2 2) 0 5=true := by decide +kernel

theorem cert0304 : band (children 8 64 196 1 130 8) 0 49=true := by decide +kernel

theorem cert0305 : band (children 8 64 196 1 130 8) 49 14=true := by decide +kernel

#print axioms cert0295
#print axioms cert0300
#print axioms cert0302
#print axioms cert0303
#print axioms cert0304
#print axioms cert0305
end W51.SparseFour
