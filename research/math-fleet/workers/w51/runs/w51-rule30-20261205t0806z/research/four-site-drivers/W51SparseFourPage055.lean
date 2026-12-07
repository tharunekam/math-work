import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0776 : band (children 9 64 240 2 64 7) 21 2=true := by decide +kernel

theorem cert0777 : band (children 9 64 240 2 64 7) 23 5=true := by decide +kernel

theorem cert0779 : band (children 9 64 240 2 64 7) 28 7=true := by decide +kernel

theorem cert0780 : band (children 9 64 240 2 64 7) 35 1=true := by decide +kernel

#print axioms cert0776
#print axioms cert0777
#print axioms cert0779
#print axioms cert0780
end W51.SparseFour
