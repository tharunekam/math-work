import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0413 : band (children 9 1 240 2 1 1) 0 2=true := by decide +kernel

theorem cert0414 : band (children 9 1 240 2 1 1) 2 2=true := by decide +kernel

theorem cert0416 : band (children 9 1 240 2 1 1) 4 7=true := by decide +kernel

theorem cert0417 : band (children 9 1 240 2 1 1) 11 1=true := by decide +kernel

theorem cert0420 : band (children 9 1 240 2 1 1) 12 13=true := by decide +kernel

#print axioms cert0413
#print axioms cert0414
#print axioms cert0416
#print axioms cert0417
#print axioms cert0420
end W51.SparseFour
