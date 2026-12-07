import W51SparseFourCalibration

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0004 : band (roots 4 77) 1 7=true := by decide +kernel

theorem cert0005 : band (roots 4 77) 8 8=true := by decide +kernel

theorem cert0007 : band (roots 5 103) 1 3=true := by decide +kernel

theorem cert0008 : band (roots 5 103) 4 1=true := by decide +kernel

theorem cert0010 : band (roots 5 103) 5 4=true := by decide +kernel

theorem cert0012 : band (roots 5 103) 9 7=true := by decide +kernel

#print axioms cert0004
#print axioms cert0005
#print axioms cert0007
#print axioms cert0008
#print axioms cert0010
#print axioms cert0012
end W51.SparseFour
