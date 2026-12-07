import W51SparseFourGlue

namespace W51.SparseFour
set_option maxRecDepth 400000
set_option maxHeartbeats 0

theorem cert0708 : band (children 9 32 240 2 32 6) 0 4=true := by decide +kernel

theorem cert0709 : band (children 9 32 240 2 32 6) 4 1=true := by decide +kernel

theorem cert0711 : band (children 9 32 240 2 32 6) 5 4=true := by decide +kernel

theorem cert0719 : band (children 9 33 240 2 1 1) 0 34=true := by decide +kernel

theorem cert0720 : band (children 9 33 240 2 1 1) 34 16=true := by decide +kernel

theorem cert0726 : band (roots 9 240) 34 1=true := by decide +kernel

theorem cert0728 : band (roots 9 240) 35 6=true := by decide +kernel

#print axioms cert0708
#print axioms cert0709
#print axioms cert0711
#print axioms cert0719
#print axioms cert0720
#print axioms cert0726
#print axioms cert0728
end W51.SparseFour
