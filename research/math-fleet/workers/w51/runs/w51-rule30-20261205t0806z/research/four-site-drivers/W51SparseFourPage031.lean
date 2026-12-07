import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0441 : band (children 9 1 240 2 1 1) 60 3=true := by decide +kernel

theorem cert0442 : band (children 9 1 240 2 1 1) 63 1=true := by decide +kernel

theorem cert0445 : band (children 9 1 240 2 1 1) 64 6=true := by decide +kernel

theorem cert0446 : band (children 9 1 240 2 1 1) 70 4=true := by decide +kernel

theorem cert0448 : band (children 9 1 240 2 1 1) 74 1=true := by decide +kernel

theorem cert0451 : band (children 9 1 240 2 1 1) 75 1=true := by decide +kernel

#print axioms cert0441
#print axioms cert0442
#print axioms cert0445
#print axioms cert0446
#print axioms cert0448
#print axioms cert0451
end W51.SparseFour
