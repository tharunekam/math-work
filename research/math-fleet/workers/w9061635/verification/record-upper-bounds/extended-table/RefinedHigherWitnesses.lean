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
    let m : ℕ := 1252963524671738828483534
    (m*(m+1)).primeFactors.card = 28 ∧ a 28 ≤ m ∧ base 28 ≤ m+1 := by
  let m : ℕ := 1252963524671738828483534
  let L : Finset ℕ := {2,17,23,41,53,73,83,199,229,607,1109,3967}
  let R : Finset ℕ := {3,5,7,11,13,19,29,31,37,43,47,59,61,89,131,173}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=9) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_28

theorem upper_exact_30 :
    let m : ℕ := 426233651527534935541730195
    (m*(m+1)).primeFactors.card = 30 ∧ a 30 ≤ m ∧ base 30 ≤ m+1 := by
  let m : ℕ := 426233651527534935541730195
  let L : Finset ℕ := {5,13,17,19,23,53,61,71,139,149,151,197,1201,5197}
  let R : Finset ℕ := {2,3,7,11,29,31,37,41,43,47,59,67,79,107,353,2027}
  have left : m.primeFactors = L :=
    factors_with_excess (e:=1) L (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors = R :=
    factors_with_excess (e:=14) R (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  exact upper_of_exact_factors (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_30

end WilsonRefinedWitnesses

