module
prelude
public import FrontierTest

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

abbrev divisors4 : List Nat := []

theorem box4 : checkBox 4 31 17 divisors4 [] = true := by decide +kernel

abbrev divisors6 : List Nat := []

theorem box6 : checkBox 6 31 17 divisors6 [3] = true := by decide +kernel

abbrev divisors11 : List Nat := [3]

theorem box11 : checkBox 11 31 17 divisors11 [5,7] = true := by decide +kernel

abbrev divisors60 : List Nat := [3,5,7]

theorem box60 : checkBox 60 31 17 divisors60 [17,43,53] = true := by decide +kernel

abbrev divisors420 : List Nat := [3,5,7,13,19]

theorem box420 : checkBox 420 31 17 divisors420 [107,251,353,409] = true := by decide +kernel

abbrev divisors52341 : List Nat := [3,5,7,11,13,17,29,31,43,47,53,59,61,67,73,89,113,179,193,197,199]

theorem box52341 : checkBox 52341 31 17 divisors52341 [44417,49261,51329,51899,52313] = true := by decide +kernel

abbrev divisors136931 : List Nat := [3,5,7,11,13,17,19,23,29,31,41,43,53,61,67,97,163,179,197,239,269,293,307,311]

theorem box136931 : checkBox 136931 31 17 divisors136931 [132749,133673,136841] = true := by decide +kernel

abbrev divisors850941 : List Nat := [3,5,7,11,13,17,19,23,31,37,43,67,89,127,131,149,193,199,229,239,251,367,397,491,601,659,733,911]

theorem box850941 : checkBox 850941 31 17 divisors850941 [336703,525209,533129,822259,846751] = true := by decide +kernel

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.box850941
