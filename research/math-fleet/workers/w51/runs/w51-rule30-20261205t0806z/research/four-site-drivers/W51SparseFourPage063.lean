import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0878 : band (children 9 128 240 2 4 3) 54 8=true := by decide +kernel

theorem cert0880 : band (children 9 128 240 2 4 3) 62 2=true := by decide +kernel

theorem cert0881 : band (children 9 128 240 1 147573952589676412932 68) 0 22=true := by decide +kernel

theorem cert0882 : band (children 9 128 240 1 147573952589676412932 68) 22 20=true := by decide +kernel

theorem cert0884 : band (children 9 128 240 1 147573952589676412932 68) 42 22=true := by decide +kernel

theorem cert0885 : band (children 9 128 240 1 147573952589676412932 68) 64 11=true := by decide +kernel

#print axioms cert0878
#print axioms cert0880
#print axioms cert0881
#print axioms cert0882
#print axioms cert0884
#print axioms cert0885
end W51.SparseFour
