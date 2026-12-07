import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0859 : band (children 9 128 240 2 4 3) 43 4=true := by decide +kernel

theorem cert0861 : band (children 9 128 240 2 4 3) 47 3=true := by decide +kernel

theorem cert0862 : band (children 9 128 240 1 9007199254740996 54) 0 19=true := by decide +kernel

theorem cert0863 : band (children 9 128 240 1 9007199254740996 54) 19 25=true := by decide +kernel

theorem cert0871 : band (children 9 128 240 2 4 3) 51 2=true := by decide +kernel

theorem cert0872 : band (children 9 128 240 1 72057594037927940 57) 0 25=true := by decide +kernel

theorem cert0873 : band (children 9 128 240 1 72057594037927940 57) 25 16=true := by decide +kernel

#print axioms cert0859
#print axioms cert0861
#print axioms cert0862
#print axioms cert0863
#print axioms cert0871
#print axioms cert0872
#print axioms cert0873
end W51.SparseFour
