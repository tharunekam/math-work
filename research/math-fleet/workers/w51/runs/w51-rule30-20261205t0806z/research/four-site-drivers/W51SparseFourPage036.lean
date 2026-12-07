import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0520 : band (children 9 8 240 2 4 3) 0 5=true := by decide +kernel

theorem cert0521 : band (children 9 8 240 2 4 3) 5 3=true := by decide +kernel

theorem cert0523 : band (children 9 8 240 2 4 3) 8 4=true := by decide +kernel

theorem cert0524 : band (children 9 8 240 2 4 3) 12 4=true := by decide +kernel

theorem cert0527 : band (children 9 8 240 2 4 3) 16 5=true := by decide +kernel

theorem cert0528 : band (children 9 8 240 2 4 3) 21 2=true := by decide +kernel

#print axioms cert0520
#print axioms cert0521
#print axioms cert0523
#print axioms cert0524
#print axioms cert0527
#print axioms cert0528
end W51.SparseFour
