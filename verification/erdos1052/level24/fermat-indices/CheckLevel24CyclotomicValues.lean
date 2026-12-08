import Level24CyclotomicValues

open Level24CyclotomicValues

example : (1949 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 5) + 1 :=
  successor_dvd (by decide : (5, 1949) ∈ witnesses)

example : (87299 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 7) + 1 :=
  successor_dvd (by decide : (7, 87299) ∈ witnesses)

example : (3559 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 25) + 1 :=
  successor_dvd (by decide : (25, 3559) ∈ witnesses)

example : (3700097 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 37) + 1 :=
  successor_dvd (by decide : (37, 3700097) ∈ witnesses)

example : (2617 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 49) + 1 :=
  successor_dvd (by decide : (49, 2617) ∈ witnesses)

example : (149867 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 53) + 1 :=
  successor_dvd (by decide : (53, 149867) ∈ witnesses)

example : (47 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 83) + 1 :=
  successor_dvd (by decide : (83, 47) ∈ witnesses)

example : (4937 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 97) + 1 :=
  successor_dvd (by decide : (97, 4937) ∈ witnesses)

example : (2447 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 101) + 1 :=
  successor_dvd (by decide : (101, 2447) ∈ witnesses)

example : (4909 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 109) + 1 :=
  successor_dvd (by decide : (109, 4909) ∈ witnesses)

example : (3209 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 113) + 1 :=
  successor_dvd (by decide : (113, 3209) ∈ witnesses)

example : (619 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 185) + 1 :=
  successor_dvd (by decide : (185, 619) ∈ witnesses)

example : (31 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 19) + 1 :=
  successor_dvd (by decide : (19, 31) ∈ witnesses)

example : (31 : Int) ∣ eval (↑(53 ^ (2^24) : Nat)) (coefficients 95) + 1 :=
  successor_dvd (by decide : (95, 31) ∈ witnesses)

#print axioms Level24CyclotomicValues.component_product
#print axioms Level24CyclotomicValues.component_shape
#print axioms Level24CyclotomicValues.successor_residue
#print axioms Level24CyclotomicValues.successor_dvd
#print axioms Level24CyclotomicValues.no_pure_successor_product
#print axioms Level24CyclotomicValues.component_requires_outside
#print axioms Level24CyclotomicValues.repeated53_obstruction
#print axioms Level24CyclotomicValues.shared_successor31
