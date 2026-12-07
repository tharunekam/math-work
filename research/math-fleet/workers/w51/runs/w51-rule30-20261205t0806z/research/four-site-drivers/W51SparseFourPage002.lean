import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0028 : band (children 6 8 128 3 0 0) 0 1=true := by decide +kernel

theorem cert0029 : band (children 6 8 128 3 0 0) 1 3=true := by decide +kernel

theorem cert0035 : band (roots 6 128) 9 7=true := by decide +kernel

theorem cert0036 : band (children 6 16 128 3 0 0) 0 3=true := by decide +kernel

theorem cert0037 : band (children 6 16 128 3 0 0) 3 2=true := by decide +kernel

theorem cert0043 : band (roots 6 128) 17 15=true := by decide +kernel

#print axioms cert0028
#print axioms cert0029
#print axioms cert0035
#print axioms cert0036
#print axioms cert0037
#print axioms cert0043
end W51.SparseFour
