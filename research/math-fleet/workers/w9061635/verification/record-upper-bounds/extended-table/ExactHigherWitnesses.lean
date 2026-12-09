import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace WilsonNewTable
open Finset OMA.S_oeis_a059958

private theorem factors {n : ℕ} (S T : Finset ℕ)
    (prime : S.filter (fun p => 2 ≤ p ∧ p.minFac = p) = S)
    (sub : T ⊆ S) (value : (∏ p ∈ S, p) * (∏ p ∈ T, p) = n) :
    n.primeFactors = S := by
  have hs := Record23.prime_of_minFac_filter S prime
  have ht : ∀ p ∈ T, p.Prime := fun p hp => hs p (sub hp)
  have spos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hs p hp).pos)
  have tpos : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (ht p hp).pos)
  rw [← value, Nat.primeFactors_mul spos.ne' tpos.ne',
    Nat.primeFactors_prod hs, Nat.primeFactors_prod ht, Finset.union_eq_left.mpr sub]

/-- An exact pair of factor supports gives both sequence bounds. -/
private theorem from_supports {m n : ℕ} (pos : 1 ≤ m) (L R : Finset ℕ)
    (left : m.primeFactors=L) (right : (m+1).primeFactors=R)
    (count : (L∪R).card=n) (sum : R.card+L.card=n) :
    (m*(m+1)).primeFactors.card=n ∧ a n ≤ m ∧ base n ≤ m+1 := by
  have actual : (m*(m+1)).primeFactors.card=n := by
    rw [Nat.primeFactors_mul (by omega : m ≠ 0) (by omega : m+1 ≠ 0),left,right,count]
  refine ⟨actual,Record23.least_le pos actual.ge,?_⟩
  apply Nat.sInf_le (s:={b : ℕ | 2 ≤ b ∧ b.primeFactors.card+(b-1).primeFactors.card=n})
  refine ⟨by omega,?_⟩
  change (m+1).primeFactors.card+(m+1-1).primeFactors.card=n
  rw [Nat.add_sub_cancel,right,left,sum]

theorem upper_exact_24 :
    let m : ℕ := 11633946302454493380
    (m*(m+1)).primeFactors.card=24 ∧ a 24 ≤ m ∧ base 24 ≤ m+1 := by
  let m : ℕ := 11633946302454493380
  let L : Finset ℕ := {2,3,5,11,17,29,37,43,61,79,97,131,367}
  let R : Finset ℕ := {7,13,19,23,31,41,53,59,139,157,3373}
  have left : m.primeFactors=L :=
    factors L {2} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_24

theorem upper_exact_25 :
    let m : ℕ := 63802619805897502530
    (m*(m+1)).primeFactors.card=25 ∧ a 25 ≤ m ∧ base 25 ≤ m+1 := by
  let m : ℕ := 63802619805897502530
  let L : Finset ℕ := {2,3,5,7,11,13,17,23,31,37,43,47,73,163,197}
  let R : Finset ℕ := {19,29,41,59,61,67,83,107,547,2411}
  have left : m.primeFactors=L :=
    factors L ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_25

theorem upper_exact_26 :
    let m : ℕ := 1891859025782808017649
    (m*(m+1)).primeFactors.card=26 ∧ a 26 ≤ m ∧ base 26 ≤ m+1 := by
  let m : ℕ := 1891859025782808017649
  let L : Finset ℕ := {3,7,29,31,47,59,67,71,181,199,229,307}
  let R : Finset ℕ := {2,5,11,13,17,19,23,37,53,61,73,83,157,313}
  have left : m.primeFactors=L :=
    factors L {3} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R {5} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_26

theorem upper_exact_27 :
    let m : ℕ := 52947359934592422422045
    (m*(m+1)).primeFactors.card=27 ∧ a 27 ≤ m ∧ base 27 ≤ m+1 := by
  let m : ℕ := 52947359934592422422045
  let L : Finset ℕ := {5,13,19,23,29,41,61,67,269,373,1087,3517}
  let R : Finset ℕ := {2,3,7,11,17,31,37,43,47,59,73,103,109,137,439}
  have left : m.primeFactors=L :=
    factors L ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_27

theorem upper_exact_28 :
    let m : ℕ := 1471233513262814351458485
    (m*(m+1)).primeFactors.card=28 ∧ a 28 ≤ m ∧ base 28 ≤ m+1 := by
  let m : ℕ := 1471233513262814351458485
  let L : Finset ℕ := {3,5,7,11,19,23,29,31,41,43,59,79,179,211,337}
  let R : Finset ℕ := {2,13,17,37,53,67,71,73,89,181,467,541,1201}
  have left : m.primeFactors=L :=
    factors L {31} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_28

theorem upper_exact_29 :
    let m : ℕ := 18278792879853273930993830
    (m*(m+1)).primeFactors.card=29 ∧ a 29 ≤ m ∧ base 29 ≤ m+1 := by
  let m : ℕ := 18278792879853273930993830
  let L : Finset ℕ := {2,5,17,23,29,37,41,43,53,59,67,79,101,503,2939}
  let R : Finset ℕ := {3,7,11,13,19,31,61,71,83,223,239,409,547,2411}
  have left : m.primeFactors=L :=
    factors L ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_29

theorem upper_exact_30 :
    let m : ℕ := 852499239793154549137029410
    (m*(m+1)).primeFactors.card=30 ∧ a 30 ≤ m ∧ base 30 ≤ m+1 := by
  let m : ℕ := 852499239793154549137029410
  let L : Finset ℕ := {2,5,13,17,23,29,43,53,59,71,73,163,181,1109,1951}
  let R : Finset ℕ := {3,7,11,19,31,37,41,47,61,79,89,113,523,619,1867}
  have left : m.primeFactors=L :=
    factors L {13} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R {3} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_30

theorem upper_exact_31 :
    let m : ℕ := 9678050031986329941647106329
    (m*(m+1)).primeFactors.card=31 ∧ a 31 ≤ m ∧ base 31 ≤ m+1 := by
  let m : ℕ := 9678050031986329941647106329
  let L : Finset ℕ := {13,29,43,59,67,71,73,167,179,193,331,2789,5471}
  let R : Finset ℕ := {2,3,5,7,11,17,19,23,31,37,41,47,53,61,79,83,251,607}
  have left : m.primeFactors=L :=
    factors L ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R {79} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_31

theorem upper_exact_32 :
    let m : ℕ := 10554943949396025018696859470
    (m*(m+1)).primeFactors.card=32 ∧ a 32 ≤ m ∧ base 32 ≤ m+1 := by
  let m : ℕ := 10554943949396025018696859470
  let L : Finset ℕ := {2,3,5,13,23,29,31,41,67,71,73,97,101,137,173,283,1399}
  let R : Finset ℕ := {7,17,19,37,43,53,59,61,79,83,89,103,191,199,6733}
  have left : m.primeFactors=L :=
    factors L ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_32

theorem upper_exact_33 :
    let m : ℕ := 9482179937586374370789191935179
    (m*(m+1)).primeFactors.card=33 ∧ a 33 ≤ m ∧ base 33 ≤ m+1 := by
  let m : ℕ := 9482179937586374370789191935179
  let L : Finset ℕ := {3,17,19,23,29,41,47,53,67,73,107,137,281,1171,27803}
  let R : Finset ℕ := {2,5,7,11,13,31,37,43,59,61,83,89,97,101,103,211,347,4889}
  have left : m.primeFactors=L :=
    factors L {3,73} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R {2} (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_33

theorem upper_exact_34 :
    let m : ℕ := 167794296636709341357863056769894
    (m*(m+1)).primeFactors.card=34 ∧ a 34 ≤ m ∧ base 34 ≤ m+1 := by
  let m : ℕ := 167794296636709341357863056769894
  let L : Finset ℕ := {2,7,11,23,29,31,41,53,79,89,97,107,131,157,3343,4833139}
  let R : Finset ℕ := {3,5,13,17,19,37,47,59,61,67,71,73,83,101,281,331,439,3581}
  have left : m.primeFactors=L :=
    factors L ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have right : (m+1).primeFactors=R :=
    factors R ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact from_supports (by decide) L R left right (by decide +kernel) (by decide +kernel)

#print axioms upper_exact_34

end WilsonNewTable
