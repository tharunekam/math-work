import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0674 : band (children 9 32 240 2 16 5) 56 1=true := by decide +kernel

theorem cert0676 : band (children 9 32 240 2 16 5) 57 1=true := by decide +kernel

theorem cert0677 : band (children 9 32 240 1 9223372036854775824 64) 0 20=true := by decide +kernel

theorem cert0678 : band (children 9 32 240 1 9223372036854775824 64) 20 12=true := by decide +kernel

theorem cert0684 : band (children 9 32 240 2 16 5) 59 2=true := by decide +kernel

theorem cert0685 : band (children 9 32 240 2 16 5) 61 4=true := by decide +kernel

theorem cert0688 : band (children 9 32 240 2 16 5) 65 2=true := by decide +kernel

#print axioms cert0674
#print axioms cert0676
#print axioms cert0677
#print axioms cert0678
#print axioms cert0684
#print axioms cert0685
#print axioms cert0688
end W51.SparseFour
