import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0501 : band (children 9 6 240 3 0 0) 6 1=true := by decide +kernel

theorem cert0503 : band (children 9 6 240 3 0 0) 7 4=true := by decide +kernel

theorem cert0510 : band (roots 9 240) 7 1=true := by decide +kernel

theorem cert0511 : band (children 9 8 240 2 1 1) 0 4=true := by decide +kernel

theorem cert0512 : band (children 9 8 240 2 1 1) 4 2=true := by decide +kernel

theorem cert0514 : band (children 9 8 240 2 1 1) 6 6=true := by decide +kernel

theorem cert0518 : band (children 9 8 240 3 0 0) 1 1=true := by decide +kernel

#print axioms cert0501
#print axioms cert0503
#print axioms cert0510
#print axioms cert0511
#print axioms cert0512
#print axioms cert0514
#print axioms cert0518
end W51.SparseFour
