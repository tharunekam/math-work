import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0969 : band (children 9 128 240 2 64 7) 34 3=true := by decide +kernel

theorem cert0976 : band (children 9 128 240 3 0 0) 7 1=true := by decide +kernel

theorem cert0983 : band (roots 9 240) 129 2=true := by decide +kernel

theorem cert0984 : band (roots 9 240) 131 5=true := by decide +kernel

theorem cert0986 : band (children 9 136 240 3 0 0) 0 2=true := by decide +kernel

#print axioms cert0969
#print axioms cert0976
#print axioms cert0983
#print axioms cert0984
#print axioms cert0986
end W51.SparseFour
