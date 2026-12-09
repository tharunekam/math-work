import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace WilsonRefinedWitnesses
open Finset OMA.S_oeis_a059958

/-- The excess can contain arbitrary prime powers supported on the known set. -/
theorem factors_with_excess {m e : ℕ} (S : Finset ℕ)
    (pr : S.filter (fun p => 2 ≤ p ∧ p.minFac = p) = S)
    (pos : 0 < e) (inside : e.primeFactors ⊆ S) (value : (∏ p ∈ S,p)*e = m) :
    m.primeFactors = S := by
  have all := Record23.prime_of_minFac_filter S pr
  have positive : 0 < ∏ p ∈ S,p := Finset.prod_pos (fun p hp => (all p hp).pos)
  rw [←value,Nat.primeFactors_mul positive.ne' pos.ne',Nat.primeFactors_prod all,
    Finset.union_eq_left.mpr inside]

/-- Exact neighboring supports bound both the threshold and exact-count index. -/
theorem upper_of_exact_factors {n m : ℕ} (hm : 1 ≤ m) (L R : Finset ℕ)
    (left : m.primeFactors = L) (right : (m+1).primeFactors = R)
    (union : (L ∪ R).card = n) (sides : R.card + L.card = n) :
    (m*(m+1)).primeFactors.card = n ∧ a n ≤ m ∧ base n ≤ m+1 := by
  have actual : (m*(m+1)).primeFactors.card = n := by
    rw [Nat.primeFactors_mul (by omega : m ≠ 0) (by omega : m+1 ≠ 0),left,right,union]
  refine ⟨actual,Record23.least_le hm actual.ge,?_⟩
  apply Nat.sInf_le (s:={b : ℕ | 2 ≤ b ∧ b.primeFactors.card+(b-1).primeFactors.card=n})
  refine ⟨by omega,?_⟩
  change (m+1).primeFactors.card+(m+1-1).primeFactors.card=n
  rw [Nat.add_sub_cancel,right,left,sides]

#print axioms factors_with_excess
#print axioms upper_of_exact_factors

theorem upper_exact_28 :
    let m : ℕ := 497808175970941461312609
    (m*(m+1)).primeFactors.card = 28 ∧ a 28 ≤ m ∧ base 28 ≤ m+1 := by
  let m : ℕ := 497808175970941461312609
  let L : Finset ℕ := {3,13,29,37,43,53,67,149,173,937,1559,2069}
  let R : Finset ℕ := {2,5,7,11,17,19,23,31,47,59,61,71,103,107,127,167}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_28

theorem upper_exact_29 :
    let m : ℕ := 6764261324039879014442009
    (m*(m+1)).primeFactors.card = 29 ∧ a 29 ≤ m ∧ base 29 ≤ m+1 := by
  let m : ℕ := 6764261324039879014442009
  let L : Finset ℕ := {13,17,19,23,37,41,47,79,197,211,593,641,787}
  let R : Finset ℕ := {2,3,5,7,11,29,43,53,59,61,67,71,107,113,193,1109}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_29

theorem upper_exact_30 :
    let m : ℕ := 220070560154507695624193565
    (m*(m+1)).primeFactors.card = 30 ∧ a 30 ≤ m ∧ base 30 ≤ m+1 := by
  let m : ℕ := 220070560154507695624193565
  let L : Finset ℕ := {3,5,11,17,19,23,43,59,67,73,79,131,181,233,33151}
  let R : Finset ℕ := {2,7,13,29,31,37,41,47,53,71,103,167,223,743,1759}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_30

theorem upper_exact_31 :
    let m : ℕ := 4041633927531596859200743719
    (m*(m+1)).primeFactors.card = 31 ∧ a 31 ≤ m ∧ base 31 ≤ m+1 := by
  let m : ℕ := 4041633927531596859200743719
  let L : Finset ℕ := {3,7,17,23,29,53,71,73,83,103,743,761,997,12821}
  let R : Finset ℕ := {2,5,11,13,19,31,37,41,43,47,59,61,79,109,137,157,587}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=4) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_31

theorem upper_exact_33 :
    let m : ℕ := 2493181384728366876899127815679
    (m*(m+1)).primeFactors.card = 33 ∧ a 33 ≤ m ∧ base 33 ≤ m+1 := by
  let m : ℕ := 2493181384728366876899127815679
  let L : Finset ℕ := {3,7,13,23,29,31,37,59,61,113,131,167,193,443,857,18311}
  let R : Finset ℕ := {2,5,11,17,19,41,43,47,53,67,71,73,79,97,101,263,883}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=256) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_33

theorem upper_exact_34 :
    let m : ℕ := 79677397220364096037340208310194
    (m*(m+1)).primeFactors.card = 34 ∧ a 34 ≤ m ∧ base 34 ≤ m+1 := by
  let m : ℕ := 79677397220364096037340208310194
  let L : Finset ℕ := {2,3,7,13,17,19,23,43,47,53,67,71,97,281,397,503,7082723}
  let R : Finset ℕ := {5,11,31,37,41,59,73,79,83,89,101,103,113,179,313,379,491}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=1) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_34

end WilsonRefinedWitnesses

