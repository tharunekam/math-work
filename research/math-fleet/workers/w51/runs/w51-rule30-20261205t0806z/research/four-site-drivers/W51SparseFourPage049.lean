import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0689 : band (children 9 32 240 1 4722366482869645213712 73) 0 27=true := by decide +kernel

theorem cert0690 : band (children 9 32 240 1 4722366482869645213712 73) 27 23=true := by decide +kernel

theorem cert0695 : band (children 9 32 240 2 16 5) 68 1=true := by decide +kernel

theorem cert0697 : band (children 9 32 240 2 16 5) 69 2=true := by decide +kernel

theorem cert0698 : band (children 9 32 240 2 16 5) 71 1=true := by decide +kernel

theorem cert0700 : band (children 9 32 240 2 16 5) 72 1=true := by decide +kernel

#print axioms cert0689
#print axioms cert0690
#print axioms cert0695
#print axioms cert0697
#print axioms cert0698
#print axioms cert0700
end W51.SparseFour
