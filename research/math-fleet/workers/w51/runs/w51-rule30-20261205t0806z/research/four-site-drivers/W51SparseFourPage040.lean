import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0575 : band (children 9 16 240 2 1 1) 8 5=true := by decide +kernel

theorem cert0579 : band (children 9 16 240 2 2 2) 0 7=true := by decide +kernel

theorem cert0580 : band (children 9 16 240 2 2 2) 7 6=true := by decide +kernel

theorem cert0582 : band (children 9 16 240 2 2 2) 13 3=true := by decide +kernel

theorem cert0583 : band (children 9 16 240 2 2 2) 16 5=true := by decide +kernel

theorem cert0589 : band (children 9 16 240 3 0 0) 2 2=true := by decide +kernel

#print axioms cert0575
#print axioms cert0579
#print axioms cert0580
#print axioms cert0582
#print axioms cert0583
#print axioms cert0589
end W51.SparseFour
