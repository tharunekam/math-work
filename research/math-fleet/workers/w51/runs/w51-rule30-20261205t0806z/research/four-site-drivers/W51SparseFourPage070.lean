import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0963 : band (children 9 128 240 2 64 7) 18 6=true := by decide +kernel

theorem cert0965 : band (children 9 128 240 2 64 7) 24 6=true := by decide +kernel

theorem cert0966 : band (children 9 128 240 2 64 7) 30 1=true := by decide +kernel

theorem cert0968 : band (children 9 128 240 2 64 7) 31 3=true := by decide +kernel

#print axioms cert0963
#print axioms cert0965
#print axioms cert0966
#print axioms cert0968
end W51.SparseFour
