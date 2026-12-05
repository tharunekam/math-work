import W51ShieldTable

namespace W51.ShieldPages
open W51.ShieldRank W51.ShieldTable

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem page16 : allIn (lawful rank) 10 16384 = true := by decide +kernel
theorem page17 : allIn (lawful rank) 10 17408 = true := by decide +kernel
theorem page18 : allIn (lawful rank) 10 18432 = true := by decide +kernel
theorem page19 : allIn (lawful rank) 10 19456 = true := by decide +kernel
theorem page20 : allIn (lawful rank) 10 20480 = true := by decide +kernel
theorem page21 : allIn (lawful rank) 10 21504 = true := by decide +kernel
theorem page22 : allIn (lawful rank) 10 22528 = true := by decide +kernel
theorem page23 : allIn (lawful rank) 10 23552 = true := by decide +kernel
theorem page24 : allIn (lawful rank) 10 24576 = true := by decide +kernel
theorem page25 : allIn (lawful rank) 10 25600 = true := by decide +kernel
theorem page26 : allIn (lawful rank) 10 26624 = true := by decide +kernel
theorem page27 : allIn (lawful rank) 10 27648 = true := by decide +kernel
theorem page28 : allIn (lawful rank) 10 28672 = true := by decide +kernel
theorem page29 : allIn (lawful rank) 10 29696 = true := by decide +kernel
theorem page30 : allIn (lawful rank) 10 30720 = true := by decide +kernel
theorem page31 : allIn (lawful rank) 10 31744 = true := by decide +kernel

theorem bank1 : allIn (lawful rank) 14 16384 = true :=
  (allIn_merge (allIn_merge (allIn_merge (allIn_merge page16 page17) (allIn_merge page18 page19)) (allIn_merge (allIn_merge page20 page21) (allIn_merge page22 page23))) (allIn_merge (allIn_merge (allIn_merge page24 page25) (allIn_merge page26 page27)) (allIn_merge (allIn_merge page28 page29) (allIn_merge page30 page31))))

#print axioms page16
#print axioms page17
#print axioms page18
#print axioms page19
#print axioms page20
#print axioms page21
#print axioms page22
#print axioms page23
#print axioms page24
#print axioms page25
#print axioms page26
#print axioms page27
#print axioms page28
#print axioms page29
#print axioms page30
#print axioms page31
#print axioms bank1
end W51.ShieldPages
