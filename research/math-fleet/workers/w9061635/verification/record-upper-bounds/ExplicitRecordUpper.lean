import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace WilsonUpper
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

def m24 : ℕ := 11633946302454493380
def left24 : Finset ℕ := {2, 3, 5, 11, 17, 29, 37, 43, 61, 79, 97, 131, 367}
def right24 : Finset ℕ := {7, 13, 19, 23, 31, 41, 53, 59, 139, 157, 3373}

theorem left_factors_24 : m24.primeFactors = left24 :=
  factors _ {2} (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem right_factors_24 : (m24 + 1).primeFactors = right24 :=
  factors _ ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem counts_24 : (m24 * (m24 + 1)).primeFactors.card = 24 ∧
    (m24 + 1).primeFactors.card + m24.primeFactors.card = 24 := by
  rw [Nat.primeFactors_mul (by decide : m24 ≠ 0) (by omega : m24+1 ≠ 0),
    left_factors_24, right_factors_24]
  decide +kernel

theorem upper_24 : a 24 ≤ m24 ∧ base 24 ≤ m24 + 1 := by
  refine ⟨Record23.least_le (by decide : 1 ≤ m24) (counts_24).1.ge, ?_⟩
  apply Nat.sInf_le (s := {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b-1).primeFactors.card = 24})
  refine ⟨by decide, ?_⟩
  change (m24 + 1).primeFactors.card + (m24 + 1 - 1).primeFactors.card = 24
  simpa only [Nat.add_sub_cancel] using (counts_24).2

#print axioms counts_24
#print axioms upper_24

def m25 : ℕ := 63802619805897502530
def left25 : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 23, 31, 37, 43, 47, 73, 163, 197}
def right25 : Finset ℕ := {19, 29, 41, 59, 61, 67, 83, 107, 547, 2411}

theorem left_factors_25 : m25.primeFactors = left25 :=
  factors _ ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem right_factors_25 : (m25 + 1).primeFactors = right25 :=
  factors _ ∅ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem counts_25 : (m25 * (m25 + 1)).primeFactors.card = 25 ∧
    (m25 + 1).primeFactors.card + m25.primeFactors.card = 25 := by
  rw [Nat.primeFactors_mul (by decide : m25 ≠ 0) (by omega : m25+1 ≠ 0),
    left_factors_25, right_factors_25]
  decide +kernel

theorem upper_25 : a 25 ≤ m25 ∧ base 25 ≤ m25 + 1 := by
  refine ⟨Record23.least_le (by decide : 1 ≤ m25) (counts_25).1.ge, ?_⟩
  apply Nat.sInf_le (s := {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b-1).primeFactors.card = 25})
  refine ⟨by decide, ?_⟩
  change (m25 + 1).primeFactors.card + (m25 + 1 - 1).primeFactors.card = 25
  simpa only [Nat.add_sub_cancel] using (counts_25).2

#print axioms counts_25
#print axioms upper_25

end WilsonUpper
