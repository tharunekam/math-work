import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert1003 : band (children 9 160 240 3 0 0) 0 4=true := by decide +kernel

theorem cert1004 : band (children 9 160 240 2 16 5) 0 24=true := by decide +kernel

theorem cert1005 : band (children 9 160 240 2 16 5) 24 17=true := by decide +kernel

theorem cert1007 : band (children 9 160 240 2 16 5) 41 16=true := by decide +kernel

theorem cert1012 : band (children 9 160 240 3 0 0) 5 1=true := by decide +kernel

theorem cert1018 : band (roots 9 240) 161 31=true := by decide +kernel

#print axioms cert1003
#print axioms cert1004
#print axioms cert1005
#print axioms cert1007
#print axioms cert1012
#print axioms cert1018
end W51.SparseFour
