import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0135 : band (children 7 64 157 2 2 2) 16 7=true := by decide +kernel

theorem cert0137 : band (children 7 64 157 2 2 2) 23 4=true := by decide +kernel

theorem cert0138 : band (children 7 64 157 2 2 2) 27 6=true := by decide +kernel

theorem cert0144 : band (children 7 64 157 3 0 0) 2 1=true := by decide +kernel

theorem cert0145 : band (children 7 64 157 3 0 0) 3 3=true := by decide +kernel

#print axioms cert0135
#print axioms cert0137
#print axioms cert0138
#print axioms cert0144
#print axioms cert0145
end W51.SparseFour
