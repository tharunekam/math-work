import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0729 : band (roots 9 240) 41 7=true := by decide +kernel

theorem cert0732 : band (children 9 48 240 3 0 0) 0 2=true := by decide +kernel

theorem cert0733 : band (children 9 48 240 2 4 3) 0 31=true := by decide +kernel

theorem cert0734 : band (children 9 48 240 2 4 3) 31 8=true := by decide +kernel

theorem cert0739 : band (children 9 48 240 3 0 0) 3 7=true := by decide +kernel

theorem cert0740 : band (children 9 48 240 3 0 0) 10 4=true := by decide +kernel

#print axioms cert0729
#print axioms cert0732
#print axioms cert0733
#print axioms cert0734
#print axioms cert0739
#print axioms cert0740
end W51.SparseFour
