import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0904 : band (children 9 128 240 1 302231454903657293676548 79) 0 17=true := by decide +kernel

theorem cert0905 : band (children 9 128 240 1 302231454903657293676548 79) 17 20=true := by decide +kernel

theorem cert0910 : band (children 9 128 240 2 4 3) 76 1=true := by decide +kernel

theorem cert0918 : band (children 9 128 240 2 8 4) 0 1=true := by decide +kernel

theorem cert0919 : band (children 9 128 240 2 8 4) 1 7=true := by decide +kernel

theorem cert0921 : band (children 9 128 240 2 8 4) 8 5=true := by decide +kernel

#print axioms cert0904
#print axioms cert0905
#print axioms cert0910
#print axioms cert0918
#print axioms cert0919
#print axioms cert0921
end W51.SparseFour
