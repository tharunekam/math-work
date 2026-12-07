import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0892 : band (children 9 128 240 2 4 3) 65 4=true := by decide +kernel

theorem cert0893 : band (children 9 128 240 2 4 3) 69 1=true := by decide +kernel

theorem cert0895 : band (children 9 128 240 2 4 3) 70 1=true := by decide +kernel

theorem cert0897 : band (children 9 128 240 1 18889465931478580854788 75) 0 27=true := by decide +kernel

theorem cert0898 : band (children 9 128 240 1 18889465931478580854788 75) 27 23=true := by decide +kernel

theorem cert0903 : band (children 9 128 240 2 4 3) 72 3=true := by decide +kernel

#print axioms cert0892
#print axioms cert0893
#print axioms cert0895
#print axioms cert0897
#print axioms cert0898
#print axioms cert0903
end W51.SparseFour
