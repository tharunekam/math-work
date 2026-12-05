import ThreeAdicValuations

#print axioms A308734Research.three_adic_free_coordinates
#print axioms A308734Research.sun_three_adic_exact_valuations

example {M k u a b x y : Nat} (hu : ¬ 3 ∣ u) (hM : M = 3^(2*k+1)*u)
    (hw : M = (2^a * 3^b)^2 + x^2 + y^2) :
    b ≤ k ∧ (3^b ∣ x ∧ ¬3^(b+1) ∣ x) ∧ (3^b ∣ y ∧ ¬3^(b+1) ∣ y) :=
  A308734Research.sun_three_adic_exact_valuations hu (hM.symm.trans hw)
