import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0057 : band (children 7 2 157 3 0 0) 1 1=true := by decide +kernel

theorem cert0062 : band (roots 7 157) 3 1=true := by decide +kernel

theorem cert0064 : band (children 7 4 157 3 0 0) 0 2=true := by decide +kernel

theorem cert0065 : band (children 7 4 157 2 4 3) 0 12=true := by decide +kernel

theorem cert0066 : band (children 7 4 157 2 4 3) 12 9=true := by decide +kernel

theorem cert0074 : band (roots 7 157) 5 3=true := by decide +kernel

#print axioms cert0057
#print axioms cert0062
#print axioms cert0064
#print axioms cert0065
#print axioms cert0066
#print axioms cert0074
end W51.SparseFour
