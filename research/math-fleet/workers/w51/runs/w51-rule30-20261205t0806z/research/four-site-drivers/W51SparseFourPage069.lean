import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0952 : band (children 9 128 240 2 16 5) 55 2=true := by decide +kernel

theorem cert0959 : band (children 9 128 240 3 0 0) 5 1=true := by decide +kernel

theorem cert0960 : band (children 9 128 240 2 64 7) 0 14=true := by decide +kernel

theorem cert0961 : band (children 9 128 240 2 64 7) 14 4=true := by decide +kernel

#print axioms cert0952
#print axioms cert0959
#print axioms cert0960
#print axioms cert0961
end W51.SparseFour
