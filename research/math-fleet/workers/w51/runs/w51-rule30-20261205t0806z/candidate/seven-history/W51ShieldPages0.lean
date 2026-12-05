import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page0 : allIn (lawful rank) 10 0 = true := by decide +kernel
theorem page1 : allIn (lawful rank) 10 1024 = true := by decide +kernel
theorem page2 : allIn (lawful rank) 10 2048 = true := by decide +kernel
theorem page3 : allIn (lawful rank) 10 3072 = true := by decide +kernel
theorem page4 : allIn (lawful rank) 10 4096 = true := by decide +kernel
theorem page5 : allIn (lawful rank) 10 5120 = true := by decide +kernel
theorem page6 : allIn (lawful rank) 10 6144 = true := by decide +kernel
theorem page7 : allIn (lawful rank) 10 7168 = true := by decide +kernel
theorem page8 : allIn (lawful rank) 10 8192 = true := by decide +kernel
theorem page9 : allIn (lawful rank) 10 9216 = true := by decide +kernel
theorem page10 : allIn (lawful rank) 10 10240 = true := by decide +kernel
theorem page11 : allIn (lawful rank) 10 11264 = true := by decide +kernel
theorem page12 : allIn (lawful rank) 10 12288 = true := by decide +kernel
theorem page13 : allIn (lawful rank) 10 13312 = true := by decide +kernel
theorem page14 : allIn (lawful rank) 10 14336 = true := by decide +kernel
theorem page15 : allIn (lawful rank) 10 15360 = true := by decide +kernel

theorem bank0 : allIn (lawful rank) 14 0 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page0 page1) (allIn_merge page2 page3)) (allIn_merge (allIn_merge page4 page5) (allIn_merge page6 page7))) (allIn_merge (allIn_merge (allIn_merge page8 page9) (allIn_merge page10 page11)) (allIn_merge (allIn_merge page12 page13) (allIn_merge page14 page15))))

#print axioms page0
#print axioms page1
#print axioms page2
#print axioms page3
#print axioms page4
#print axioms page5
#print axioms page6
#print axioms page7
#print axioms page8
#print axioms page9
#print axioms page10
#print axioms page11
#print axioms page12
#print axioms page13
#print axioms page14
#print axioms page15
#print axioms bank0
end W51.ShieldPages
