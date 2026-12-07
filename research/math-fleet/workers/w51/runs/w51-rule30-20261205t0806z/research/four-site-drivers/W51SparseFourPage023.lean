import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0341 : band (children 8 96 196 3 0 0) 9 6=true := by decide +kernel

theorem cert0348 : band (roots 8 196) 97 31=true := by decide +kernel

theorem cert0349 : band (children 8 128 196 3 0 0) 0 1=true := by decide +kernel

theorem cert0350 : band (children 8 128 196 2 2 2) 0 9=true := by decide +kernel

theorem cert0351 : band (children 8 128 196 2 2 2) 9 5=true := by decide +kernel

theorem cert0356 : band (children 8 128 196 2 4 3) 0 10=true := by decide +kernel

#print axioms cert0341
#print axioms cert0348
#print axioms cert0349
#print axioms cert0350
#print axioms cert0351
#print axioms cert0356
end W51.SparseFour
