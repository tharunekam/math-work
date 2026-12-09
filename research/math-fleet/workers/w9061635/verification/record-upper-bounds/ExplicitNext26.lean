import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace WilsonUpper
open Finset OMA.S_oeis_a059958

def m26 : ℕ := 4010464608748646241830
def left26 : Finset ℕ := {2, 5, 7, 13, 17, 29, 41, 47, 53, 59, 61, 109, 347, 643}
def right26 : Finset ℕ := {3, 11, 19, 23, 31, 37, 79, 107, 191, 359, 563, 743}

private theorem squarefree_factors {n : ℕ} (S : Finset ℕ)
    (prime : S.filter (fun p => 2 ≤ p ∧ p.minFac = p) = S)
    (product : (∏ p ∈ S, p) = n) : n.primeFactors = S := by
  have hp := Record23.prime_of_minFac_filter S prime
  rw [← product, Nat.primeFactors_prod hp]

theorem left_factors_26 : m26.primeFactors = left26 :=
  squarefree_factors _ (by decide +kernel) (by decide +kernel)

theorem right_factors_26 : (m26 + 1).primeFactors = right26 :=
  squarefree_factors _ (by decide +kernel) (by decide +kernel)

theorem counts_26 : (m26 * (m26 + 1)).primeFactors.card = 26 ∧
    (m26 + 1).primeFactors.card + m26.primeFactors.card = 26 := by
  rw [Nat.primeFactors_mul (by decide : m26 ≠ 0) (by omega : m26 + 1 ≠ 0),
    left_factors_26, right_factors_26]
  decide +kernel

theorem upper_26 : a 26 ≤ m26 ∧ base 26 ≤ m26 + 1 := by
  refine ⟨Record23.least_le (by decide : 1 ≤ m26) counts_26.1.ge, ?_⟩
  apply Nat.sInf_le (s := {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b-1).primeFactors.card = 26})
  refine ⟨by decide, ?_⟩
  change (m26 + 1).primeFactors.card + (m26 + 1 - 1).primeFactors.card = 26
  simpa only [Nat.add_sub_cancel] using counts_26.2

/-- Whenever an exact-count base exists, its predecessor is also a threshold witness. -/
theorem threshold_le_exact_predecessor {n w : ℕ} (hw : 2 ≤ w)
    (hew : w.primeFactors.card + (w-1).primeFactors.card = n) : a n ≤ base n - 1 := by
  let T : Set ℕ := {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b-1).primeFactors.card = n}
  have hne : T.Nonempty := ⟨w,hw,hew⟩
  have hbase : base n ∈ T := Nat.sInf_mem hne
  obtain ⟨hb,he⟩ := hbase
  let m := base n - 1
  have hpos : 1 ≤ m := by dsimp [m]; omega
  have hs : m + 1 = base n := by dsimp [m]; omega
  have hcounts : (m + 1).primeFactors.card + m.primeFactors.card = n := by
    rw [hs]
    exact he
  have cop : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  have hDisj : Disjoint m.primeFactors (m+1).primeFactors := by
    apply Finset.disjoint_left.mpr
    intro p hleft hright
    have hd := Nat.dvd_gcd (Nat.mem_primeFactors.mp hleft).2.1 (Nat.mem_primeFactors.mp hright).2.1
    rw [cop.gcd_eq_one] at hd
    exact (Nat.mem_primeFactors.mp hleft).1.not_dvd_one hd
  have hc : (m * (m+1)).primeFactors.card = n := by
    rw [cop.primeFactors_mul, Finset.card_union_of_disjoint hDisj]
    omega
  exact Record23.least_le hpos hc.ge

theorem a26_le_exact_predecessor : a 26 ≤ base 26 - 1 := by
  apply threshold_le_exact_predecessor (w := m26 + 1) (by decide)
  simpa only [Nat.add_sub_cancel] using counts_26.2

#print axioms counts_26
#print axioms upper_26
#print axioms threshold_le_exact_predecessor
#print axioms a26_le_exact_predecessor
end WilsonUpper
