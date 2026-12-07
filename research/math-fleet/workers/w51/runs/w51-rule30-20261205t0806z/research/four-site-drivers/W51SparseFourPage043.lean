import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0618 : band (children 9 32 240 2 1 1) 19 5=true := by decide +kernel

theorem cert0619 : band (children 9 32 240 2 1 1) 24 2=true := by decide +kernel

theorem cert0622 : band (children 9 32 240 2 1 1) 26 7=true := by decide +kernel

theorem cert0623 : band (children 9 32 240 2 1 1) 33 3=true := by decide +kernel

theorem cert0625 : band (children 9 32 240 2 1 1) 36 7=true := by decide +kernel

#print axioms cert0618
#print axioms cert0619
#print axioms cert0622
#print axioms cert0623
#print axioms cert0625
end W51.SparseFour
