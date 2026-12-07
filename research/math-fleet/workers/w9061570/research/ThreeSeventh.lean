import FormalConjectures.OEIS.«67599»
import Mathlib.Data.Nat.Digits.Lemmas

namespace OeisA67599Research

/-- The list/permutation and decimal expansion proofs adapt the upstream R1.H2
by caa1982. Here the first prime is three with multiplicity seven. -/
theorem three_seventh_encoding (q : ℕ) (hgt : 3 < q) (hq : q.Prime) :
    OeisA67599.a (2187 * q) = 370 * 10 ^ (Nat.digits 10 q).length + 10 * q + 1 := by
  have hpf : (2187 * q).primeFactorsList = [3, 3, 3, 3, 3, 3, 3, q] := by
    have hperm : ([3, 3, 3, 3, 3, 3, 3, q] : List ℕ).Perm (2187 * q).primeFactorsList := by
      apply Nat.primeFactorsList_unique
      · simp; ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · exact hq
    have hpw : ([3, 3, 3, 3, 3, 3, 3, q] : List ℕ).Pairwise (· ≤ ·) := by
      simp [List.pairwise_cons, Nat.le_of_lt hgt]
    exact (List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw
      (Nat.primeFactorsList_sorted (2187 * q)).pairwise hperm).symm
  have hge2 : ¬ (2187 * q < 2) := by omega
  have hdiff : (3 : ℕ) ≠ q := by omega
  have hdedup : ([3, 3, 3, 3, 3, 3, 3, q] : List ℕ).dedup = [3, q] := by
    rw [List.dedup_cons_of_mem (by simp), List.dedup_cons_of_mem (by simp),
        List.dedup_cons_of_mem (by simp), List.dedup_cons_of_mem (by simp),
        List.dedup_cons_of_mem (by simp), List.dedup_cons_of_mem (by simp), List.dedup_cons_of_notMem (by simp [hdiff]),
        List.dedup_cons_of_notMem (by simp), List.dedup_nil]
  have hc3 : ([3, 3, 3, 3, 3, 3, 3, q] : List ℕ).count 3 = 7 := by
    simp [List.count_cons, hdiff.symm]
  have hcq : ([3, 3, 3, 3, 3, 3, 3, q] : List ℕ).count q = 1 := by
    simp [List.count_cons, hdiff]
  unfold OeisA67599.a
  rw [if_neg hge2, hpf, hdedup]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, hc3, hcq, List.foldl_cons, List.foldl_nil, OeisA67599.concatenateNats]
  have hd7 : (Nat.digits 10 7).length = 1 := by decide
  have hd3 : (Nat.digits 10 3).length = 1 := by decide
  have hd1 : (Nat.digits 10 1).length = 1 := by decide
  rw [hd7, hd3, hd1]
  ring


/-- The 3^7 candidate family obtained from the complete two-prime search.
The prime-to-fixed-point argument follows ArtemCherbaev's R1 reduction. -/
theorem fixed_point_of_three_seventh_prime :
    (∃ t : ℕ, Nat.Prime ((3700 * 10 ^ (665 + 930 * t) + 1) / 2177)) →
      ∃ n : ℕ, 2 ≤ n ∧ OeisA67599.a n = n := by
  rintro ⟨t, hprime⟩
  let k := 665 + 930 * t
  let b := (10 : ℕ) ^ k
  let q := (3700 * b + 1) / 2177
  have hperiod : (10 : ℕ) ^ 930 ≡ 1 [MOD 2177] := by decide
  have hbmod : b ≡ 10 ^ 665 [MOD 2177] := by
    change (10 : ℕ) ^ (665 + 930 * t) ≡ 10 ^ 665 [MOD 2177]
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using (hperiod.pow t).mul_left ((10 : ℕ) ^ 665)
  have hbase : 3700 * (10 : ℕ) ^ 665 + 1 ≡ 0 [MOD 2177] := by decide
  have hdiv : 2177 ∣ 3700 * b + 1 := Nat.modEq_zero_iff_dvd.mp
    ((((Nat.ModEq.refl 3700).mul hbmod).add (Nat.ModEq.refl 1)).trans hbase)
  have heq : q * 2177 = 3700 * b + 1 := Nat.div_mul_cancel hdiv
  have hb : 10 ≤ b := by
    change 10 ≤ (10 : ℕ) ^ (665 + 930 * t)
    rw [pow_add]
    exact le_trans (by decide : 10 ≤ (10 : ℕ) ^ 665)
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hl : k < (Nat.digits 10 q).length :=
    (Nat.lt_digits_length_iff (by decide) q).2 (show b ≤ q by omega)
  have hu : (Nat.digits 10 q).length ≤ k + 1 := by
    apply (Nat.digits_length_le_iff (by decide) q).2
    rw [pow_succ]
    change q < b * 10
    omega
  have hd : (Nat.digits 10 q).length = k + 1 := by omega
  refine ⟨2187 * q, by omega, ?_⟩
  rw [three_seventh_encoding q (by omega) hprime, hd, pow_succ]
  change 370 * (b * 10) + 10 * q + 1 = 2187 * q
  omega

end OeisA67599Research
