import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0849 : band (children 9 128 240 2 4 3) 33 1=true := by decide +kernel

theorem cert0850 : band (children 9 128 240 1 137438953476 38) 0 46=true := by decide +kernel

theorem cert0851 : band (children 9 128 240 1 137438953476 38) 46 32=true := by decide +kernel

theorem cert0856 : band (children 9 128 240 2 4 3) 35 2=true := by decide +kernel

theorem cert0858 : band (children 9 128 240 2 4 3) 37 6=true := by decide +kernel

#print axioms cert0849
#print axioms cert0850
#print axioms cert0851
#print axioms cert0856
#print axioms cert0858
end W51.SparseFour
