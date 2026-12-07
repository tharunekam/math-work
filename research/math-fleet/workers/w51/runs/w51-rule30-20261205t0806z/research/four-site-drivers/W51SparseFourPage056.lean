import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0790 : band (roots 9 240) 65 3=true := by decide +kernel

theorem cert0791 : band (roots 9 240) 68 3=true := by decide +kernel

theorem cert0796 : band (roots 9 240) 71 2=true := by decide +kernel

theorem cert0797 : band (roots 9 240) 73 4=true := by decide +kernel

theorem cert0799 : band (roots 9 240) 77 12=true := by decide +kernel

theorem cert0801 : band (roots 9 240) 89 7=true := by decide +kernel

#print axioms cert0790
#print axioms cert0791
#print axioms cert0796
#print axioms cert0797
#print axioms cert0799
#print axioms cert0801
end W51.SparseFour
