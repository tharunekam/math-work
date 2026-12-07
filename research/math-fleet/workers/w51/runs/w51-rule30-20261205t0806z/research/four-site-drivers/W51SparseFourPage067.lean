import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0932 : band (children 9 128 240 2 16 5) 28 6=true := by decide +kernel

theorem cert0933 : band (children 9 128 240 2 16 5) 34 4=true := by decide +kernel

theorem cert0935 : band (children 9 128 240 2 16 5) 38 4=true := by decide +kernel

theorem cert0936 : band (children 9 128 240 2 16 5) 42 3=true := by decide +kernel

theorem cert0940 : band (children 9 128 240 2 16 5) 45 1=true := by decide +kernel

#print axioms cert0932
#print axioms cert0933
#print axioms cert0935
#print axioms cert0936
#print axioms cert0940
end W51.SparseFour
