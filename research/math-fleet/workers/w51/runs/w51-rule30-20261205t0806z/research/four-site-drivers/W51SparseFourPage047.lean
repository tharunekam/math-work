import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0664 : band (children 9 32 240 2 16 5) 43 6=true := by decide +kernel

theorem cert0666 : band (children 9 32 240 2 16 5) 49 2=true := by decide +kernel

theorem cert0667 : band (children 9 32 240 2 16 5) 51 1=true := by decide +kernel

theorem cert0671 : band (children 9 32 240 2 16 5) 52 2=true := by decide +kernel

theorem cert0672 : band (children 9 32 240 2 16 5) 54 2=true := by decide +kernel

#print axioms cert0664
#print axioms cert0666
#print axioms cert0667
#print axioms cert0671
#print axioms cert0672
end W51.SparseFour
