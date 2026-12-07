import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0802 : band (children 9 96 240 3 0 0) 0 8=true := by decide +kernel

theorem cert0803 : band (children 9 96 240 3 0 0) 8 2=true := by decide +kernel

theorem cert0805 : band (children 9 96 240 3 0 0) 10 5=true := by decide +kernel

theorem cert0811 : band (roots 9 240) 97 31=true := by decide +kernel

theorem cert0813 : band (children 9 128 240 2 1 1) 0 1=true := by decide +kernel

theorem cert0814 : band (children 9 128 240 1 5 3) 0 52=true := by decide +kernel

#print axioms cert0802
#print axioms cert0803
#print axioms cert0805
#print axioms cert0811
#print axioms cert0813
#print axioms cert0814
end W51.SparseFour
