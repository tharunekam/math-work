import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0941 : band (children 9 128 240 2 16 5) 46 1=true := by decide +kernel

theorem cert0943 : band (children 9 128 240 2 16 5) 47 2=true := by decide +kernel

theorem cert0945 : band (children 9 128 240 1 18014398509482000 55) 0 29=true := by decide +kernel

theorem cert0946 : band (children 9 128 240 1 18014398509482000 55) 29 14=true := by decide +kernel

theorem cert0951 : band (children 9 128 240 2 16 5) 50 5=true := by decide +kernel

#print axioms cert0941
#print axioms cert0943
#print axioms cert0945
#print axioms cert0946
#print axioms cert0951
end W51.SparseFour
