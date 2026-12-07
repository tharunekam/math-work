import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0769 : band (children 9 64 240 2 64 7) 0 4=true := by decide +kernel

theorem cert0770 : band (children 9 64 240 2 64 7) 4 6=true := by decide +kernel

theorem cert0772 : band (children 9 64 240 2 64 7) 10 6=true := by decide +kernel

theorem cert0773 : band (children 9 64 240 2 64 7) 16 5=true := by decide +kernel

#print axioms cert0769
#print axioms cert0770
#print axioms cert0772
#print axioms cert0773
end W51.SparseFour
