import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0431 : band (children 9 1 240 2 1 1) 48 1=true := by decide +kernel

theorem cert0432 : band (children 9 1 240 2 1 1) 49 1=true := by decide +kernel

theorem cert0434 : band (children 9 1 240 2 1 1) 50 1=true := by decide +kernel

theorem cert0438 : band (children 9 1 240 2 1 1) 51 5=true := by decide +kernel

theorem cert0439 : band (children 9 1 240 2 1 1) 56 4=true := by decide +kernel

#print axioms cert0431
#print axioms cert0432
#print axioms cert0434
#print axioms cert0438
#print axioms cert0439
end W51.SparseFour
