import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0757 : band (children 9 64 240 2 4 3) 0 8=true := by decide +kernel

theorem cert0758 : band (children 9 64 240 2 4 3) 8 1=true := by decide +kernel

theorem cert0760 : band (children 9 64 240 2 4 3) 9 4=true := by decide +kernel

theorem cert0765 : band (children 9 64 240 3 0 0) 3 2=true := by decide +kernel

theorem cert0766 : band (children 9 64 240 3 0 0) 5 1=true := by decide +kernel

#print axioms cert0757
#print axioms cert0758
#print axioms cert0760
#print axioms cert0765
#print axioms cert0766
end W51.SparseFour
