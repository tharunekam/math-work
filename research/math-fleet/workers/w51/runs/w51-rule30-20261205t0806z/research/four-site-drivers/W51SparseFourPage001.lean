import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0013 : band (roots 5 103) 16 1=true := by decide +kernel

theorem cert0015 : band (roots 5 103) 17 15=true := by decide +kernel

theorem cert0018 : band (roots 6 128) 1 1=true := by decide +kernel

theorem cert0019 : band (children 6 2 128 3 0 0) 0 1=true := by decide +kernel

theorem cert0020 : band (children 6 2 128 3 0 0) 1 1=true := by decide +kernel

theorem cert0025 : band (roots 6 128) 3 2=true := by decide +kernel

theorem cert0027 : band (roots 6 128) 5 3=true := by decide +kernel

#print axioms cert0013
#print axioms cert0015
#print axioms cert0018
#print axioms cert0019
#print axioms cert0020
#print axioms cert0025
#print axioms cert0027
end W51.SparseFour
