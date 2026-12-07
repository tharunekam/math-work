import PrefixData
open A257926Finite.PrefixData
set_option maxRecDepth 65536
set_option maxHeartbeats 0
example : primePrefix 0 = 0 := by decide
example : primePrefix 3 = 1 := by decide
example : primePrefix 65536 = 6542 := by decide
example : primePrefix 200000 = 17984 := by decide
