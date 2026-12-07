import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0925 : band (children 9 128 240 2 16 5) 0 7=true := by decide +kernel

theorem cert0926 : band (children 9 128 240 2 16 5) 7 8=true := by decide +kernel

theorem cert0928 : band (children 9 128 240 2 16 5) 15 9=true := by decide +kernel

theorem cert0929 : band (children 9 128 240 2 16 5) 24 4=true := by decide +kernel

#print axioms cert0925
#print axioms cert0926
#print axioms cert0928
#print axioms cert0929
end W51.SparseFour
