import RefinedHigherWitnesses

namespace WilsonExpandedWitnesses
open Finset OMA.S_oeis_a059958 WilsonRefinedWitnesses

theorem upper_exact_30 :
    let m : ℕ := 117856939876894379285296094
    (m*(m+1)).primeFactors.card=30 ∧ a 30≤m ∧ base 30≤m+1 := by
  let m : ℕ := 117856939876894379285296094
  let L : Finset ℕ := {2,13,17,37,41,43,71,107,131,151,193,3919,35963}
  let R : Finset ℕ := {3,5,7,11,19,23,29,31,53,59,67,73,83,89,97,137,173}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_30

theorem upper_exact_31 :
    let m : ℕ := 2573554987751479983938279670
    (m*(m+1)).primeFactors.card=31 ∧ a 31≤m ∧ base 31≤m+1 := by
  let m : ℕ := 2573554987751479983938279670
  let L : Finset ℕ := {2,3,5,7,11,17,37,43,53,67,71,73,79,107,137,593,3259}
  let R : Finset ℕ := {13,19,29,31,41,59,61,89,101,157,233,281,761,1117}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_31

theorem upper_exact_33 :
    let m : ℕ := 1795967816867134478998624752635
    (m*(m+1)).primeFactors.card=33 ∧ a 33≤m ∧ base 33≤m+1 := by
  let m : ℕ := 1795967816867134478998624752635
  let L : Finset ℕ := {5,7,11,19,31,37,61,67,73,79,113,137,163,461,617,12653}
  let R : Finset ℕ := {2,3,13,17,23,29,41,43,53,71,89,97,101,103,151,167,67577}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=2) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_33

theorem upper_exact_34 :
    let m : ℕ := 35516659231848431785222277597394
    (m*(m+1)).primeFactors.card=34 ∧ a 34≤m ∧ base 34≤m+1 := by
  let m : ℕ := 35516659231848431785222277597394
  let L : Finset ℕ := {2,3,7,11,13,23,29,31,37,41,89,97,409,541,761,2053,7019}
  let R : Finset ℕ := {5,17,19,43,47,53,59,61,71,79,83,103,107,149,151,331,1493}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=9) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_34

end WilsonExpandedWitnesses
