import PrimePowerSectorFactors
open PrimePowerSectorFactors
#print axioms factorization
#print axioms factor_dvd_same_mod_eight_one
#print axioms factor_dvd_opposite_mod_eight_three
example : factor 1 3 ∣ factor 1 51 :=
  factor_dvd_same_mod_eight_one (m := 3) (p := 17) (by decide) (by decide) (by decide)
example : factor (-1) 3 ∣ factor 1 33 :=
  factor_dvd_opposite_mod_eight_three (s := -1) (m := 3) (p := 11) (by decide) (by decide) (by decide)
example : factor 1 3 ∣ factor (-1) 33 :=
  factor_dvd_opposite_mod_eight_three (s := 1) (m := 3) (p := 11) (by decide) (by decide) (by decide)
