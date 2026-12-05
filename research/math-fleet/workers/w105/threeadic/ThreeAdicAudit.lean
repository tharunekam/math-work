import ThreeAdic

#print axioms A308734Research.nine_pow_dvd_norm_iff
#print axioms A308734Research.three_adic_ternary_descent
#print axioms A308734Research.three_adic_odd_exponent_bound
#print axioms A308734Research.sun_three_adic_exponent_bound

example {M k u a b x y : Nat} (hu : ¬ 3 ∣ u) (hv : M = 3^(2*k+1)*u)
    (hr : M = (2^a * 3^b)^2 + x^2 + y^2) : b ≤ k :=
  A308734Research.sun_three_adic_exponent_bound hu (hv.symm.trans hr)
