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
    let m : ℕ := 1607359864908099906562089367950
    (m*(m+1)).primeFactors.card=33 ∧ a 33≤m ∧ base 33≤m+1 := by
  let m : ℕ := 1607359864908099906562089367950
  let L : Finset ℕ := {2,3,5,7,23,29,41,43,59,73,83,101,107,127,131,181,317,353}
  let R : Finset ℕ := {11,13,17,19,31,47,53,61,67,79,103,179,313,383,1567}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=5) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=403) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_33

theorem upper_exact_34 :
    let m : ℕ := 20261534636809373880323169849030
    (m*(m+1)).primeFactors.card=34 ∧ a 34≤m ∧ base 34≤m+1 := by
  let m : ℕ := 20261534636809373880323169849030
  let L : Finset ℕ := {2,3,5,7,11,13,17,23,29,31,37,41,53,67,73,83,97,107,109,227,229}
  let R : Finset ℕ := {19,47,59,71,79,89,113,179,271,509,761,2381,152381}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_34

theorem improved_upper_exact_30 :
    let m : ℕ := 58230191320850426443427939
    (m*(m+1)).primeFactors.card=30 ∧ a 30≤m ∧ base 30≤m+1 := by
  let m : ℕ := 58230191320850426443427939
  let L : Finset ℕ := {7,11,17,31,47,59,67,71,101,109,151,199,499,659}
  let R : Finset ℕ := {2,3,5,13,19,23,29,37,41,43,53,97,163,311,373,929}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=2) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms improved_upper_exact_30

theorem improved_upper_exact_33 :
    let m : ℕ := 1546016031123787394331698024564
    (m*(m+1)).primeFactors.card=33 ∧ a 33≤m ∧ base 33≤m+1 := by
  let m : ℕ := 1546016031123787394331698024564
  let L : Finset ℕ := {2,7,11,19,29,37,47,53,61,73,83,293,487,643,1543,1889}
  let R : Finset ℕ := {3,5,13,17,23,31,41,71,79,89,101,103,109,127,163,937,1453}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=2) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms improved_upper_exact_33

theorem improved_upper_exact_34 :
    let m : ℕ := 9044277138055551257135420356569
    (m*(m+1)).primeFactors.card=34 ∧ a 34≤m ∧ base 34≤m+1 := by
  let m : ℕ := 9044277138055551257135420356569
  let L : Finset ℕ := {3,11,17,23,29,43,47,53,101,103,107,113,163,173,1223,4729}
  let R : Finset ℕ := {2,5,7,13,19,31,37,41,61,67,79,89,97,167,191,283,653,677}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=11) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms improved_upper_exact_34

theorem improved_upper_exact_31 :
    let m : ℕ := 2357150345401794077711145569
    (m*(m+1)).primeFactors.card=31 ∧ a 31≤m ∧ base 31≤m+1 := by
  let m : ℕ := 2357150345401794077711145569
  let L : Finset ℕ := {29,31,41,47,59,61,71,79,223,277,457,971,2459}
  let R : Finset ℕ := {2,3,5,7,11,13,17,19,23,37,43,53,73,107,197,251,439,739}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms improved_upper_exact_31

theorem sharper_upper_exact_34 :
    let m : ℕ := 5242673645371019522913412196109
    (m*(m+1)).primeFactors.card=34 ∧ a 34≤m ∧ base 34≤m+1 := by
  let m : ℕ := 5242673645371019522913412196109
  let L : Finset ℕ := {3,7,11,37,41,47,59,61,71,97,127,167,277,331,2467,2677}
  let R : Finset ℕ := {2,5,13,17,19,23,29,31,43,67,73,89,103,113,227,397,457,673}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms sharper_upper_exact_34

theorem sharper_upper_exact_31 :
    let m : ℕ := 1918481460488968448250429329
    (m*(m+1)).primeFactors.card=31 ∧ a 31≤m ∧ base 31≤m+1 := by
  let m : ℕ := 1918481460488968448250429329
  let L : Finset ℕ := {7,11,17,23,29,31,43,47,67,71,79,97,193,251,19861}
  let R : Finset ℕ := {2,3,5,13,19,37,53,101,103,109,113,127,199,293,347,401}
  have left : m.primeFactors=L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms sharper_upper_exact_31


theorem sharper_upper_exact_33 :
    let m : ℕ := 1110055959730226301023786976420
    (m * (m + 1)).primeFactors.card = 33 ∧ a 33 ≤ m ∧ base 33 ≤ m + 1 := by
  let m : ℕ := 1110055959730226301023786976420
  let L : Finset ℕ := {2, 3, 5, 17, 29, 31, 43, 47, 59, 71, 83, 107, 149, 167, 419, 983, 1571}
  let R : Finset ℕ := {7, 11, 13, 19, 23, 37, 41, 53, 97, 101, 109, 211, 223, 281, 367, 6091}
  have left : m.primeFactors = L :=
    factors_with_excess (e := 2) L (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel)
  have right : (m + 1).primeFactors = R :=
    factors_with_excess (e := 1) R (by decide +kernel) (by decide)
      (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right
    (by decide +kernel) (by decide +kernel)

#print axioms sharper_upper_exact_33

end WilsonExpandedWitnesses
