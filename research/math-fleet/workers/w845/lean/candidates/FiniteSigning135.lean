import OMAStatements.S_mo_151173

/-!
# A finite signed partition product through degree 135

The nine-row kernel computation adapts `PartitionNine.seed106` from the canonical
reduction `mo-151173.R1`. The W845 search began with @grigiq's published
degree-112 signs, varied the intermediate sign histories, then extended a
resulting finite witness. The original question is due to David S. Newman. The registered Lean statement
credits Sudharsan Rajendiran.
-/

namespace MathFleet.W845

open PowerSeries OMA.S_mo_151173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first 136 unshifted coefficients have a simultaneous signed witness.
The masks record the negative signs in the nine rows starting at multiplicity one. -/
private theorem unshifted_seed135 : ∃ a : ℕ → ℕ → ℤ,
    (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
    ∀ i < 136, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1 := by
  let masks : Array ℕ := #[30329608236667132955464269712683105775584,37909397374720365909,6618258117193,1509168469,21969664,143480,294784,5833,4261]
  let a (k j : ℕ) : ℤ := if 0 < j ∧ ((masks[k-1]?).getD 0).testBit (j-1) then -1 else 1
  let base := Array.ofFn fun i : Fin 136 => if i.val = 0 then (1 : ℤ) else 0
  let step (k : ℕ) (prev : Array ℤ) : Array ℤ := Array.ofFn fun i : Fin 136 =>
    ∑ d ∈ Finset.range (i.val+1), if k ∣ d then a k (d/k) * (prev[i.val-d]?).getD 0 else 0
  have hcorrect (ks : List ℕ) (i : ℕ) (hi : i < 136) :
      ((ks.foldr step base)[i]?).getD 0 =
        coeff i ((ks.map fun k => signedFactor k (a k)).prod) := by
    induction ks generalizing i with
    | nil => simp [base,hi,coeff_one]
    | cons k ks ih =>
      simp only [List.foldr_cons, step,Array.getElem?_ofFn,hi,dif_pos,Option.getD_some,
        List.map_cons,List.prod_cons,coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply Finset.sum_congr rfl
      intro d hd
      simp only [signedFactor,coeff_mk]
      rw [ih (i-d) (by omega)]
      split <;> simp [signedFactor]
  let parts : List ℕ := [1,2,3,4,5,6,7,8,9]
  let history : Array (Array ℤ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    #[1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, 1, 0, 0, 1, -1, -1, -1, 1, -1, -1, 0, -1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 0, 1, -1, -1, 1, -1, -1, 1, 0, 0, -1, 1, 1, 1, 1, 1, -2, 0, 2, 1, -1, 1, -1, -1, 0, 2, -2, 0, -1, -1, -1, 1, 0, 0, 0, 0, 2, -1, 1, 1, 0, 0, 2, 2, -2, 0, 1, -1, 0, 0, -2, 0, 0, 0, 0, -1, 2, 0, 2, 0, 2, -2, 0, 2],
    #[1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 0, 1, -1, 0, 2, 0, -1, -1, 1, -1, 0, 2, -1, -2, 0, 2, 0, 0, 2, -1, -1, 1, 3, -1, -1, 3, -1, -1, 2, 2, -2, -2, 4, -2, -2, 2, -1, -3, -1, 5, -1, -1, 3, 0, -2, 2, 6, -2, -2, 4, -1, -3, 0, 5, -5, -3, 5, -2, -4, 1, 3, -3, -2, 8, -1, -3, 2, 4, -3, 0, 8, -2, -6, 3, 3, -4, -2, 8, -6, -4, 4, 0, -5, -1, 6, -4, -2, 6, 0, -4, 2, 7, 0, 0, 6, 0, -8, 0, 6, -3, 0, 2, -4, -6, 2, 4, -1, 1, 6, -4, 0, 4, 4, -3, 3, 6],
    #[1, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, -2, 0, 1, 2, 1, 0, -1, -1, 1, 2, 1, -1, -2, 0, 0, 2, 1, 0, -2, 0, 2, 2, 1, 0, -1, -1, 1, 3, 0, -1, 0, 0, 0, 3, 2, -1, 0, 2, 0, 1, 2, -2, -1, 1, 1, 0, 1, -1, -1, 1, 3, 2, 1, -1, -1, 0, 2, 2, 2, -4, -2, -1, 2, 0, 3, -1, -3, -1, 4, 1, 0, 1, 1, -2, 2, 5, 0, -5, 4, 1, 0, 5, 4, -7, -2, 5, 0, 0, 5, -5, -6, 3, 4, 0, 1, 1, -1, 3, 4, 8, -1, -3, 3, 5, -1, 6, 3, -9, -11, 11, 3, 1, 4, 1, -15, 3, 19, 11, -3, 6, 1],
    #[1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, 2, 0, -1, -1, 1, 3, 2, 0, -1, 0, 2, 3, 2, 0, -1, 0, 3, 2, 2, 0, 0, 1, 2, 4, 2, 1, 1, 1, 3, 3, 4, 1, 0, 1, 3, 4, 4, 2, 0, 1, 4, 6, 5, 4, -1, 1, 5, 6, 6, 2, 0, -2, 3, 9, 4, 3, -1, 0, 3, 8, 9, 3, -2, 3, 3, 7, 5, 3, 0, -2, 4, 5, 0, 2, 1, 5, 1, 4, 3, 1, 2, 9, 3, -1, 2, 2, 2, 3, 8, 2, -8, 7, 0, 6, 7, 4, -3, -7, 9, 6, 7, 3, -1, -4, 5, 14, 6, 4, 6, 6, 3, 7, 15, 3, 11, 7, 4, -2, 14, 14, 8, -3, 12, 9],
    #[1, 0, 0, 0, -1, 1, 1, 1, 0, -2, 0, 0, 2, 2, -1, -1, -1, 1, 3, 1, 0, -1, -1, 2, 2, 1, 0, -2, 1, 1, 2, 2, -1, 0, 0, 2, 3, 1, 1, -1, 0, 2, 3, 2, 0, -1, 0, 2, 4, 3, 0, -1, 0, 3, 5, 5, -1, -2, 0, 1, 9, 4, 0, -3, -4, 7, 6, 8, 3, -7, 1, 4, 10, 10, -1, 1, -3, 3, 12, 4, 5, -1, 0, 7, 3, 9, 5, 2, 6, 5, 8, 5, 2, 8, 3, 6, 14, 2, 3, 3, 6, 14, 5, 14, 0, -2, 16, 8, 15, 5, 1, 6, 6, 18, 20, 8, -1, 4, 4, 22, 29, 16, 5, -15, 0, 23, 28, 32, -4, -15, -2, 8, 40, 22, -2, 5],
    #[1, 0, 0, -1, -1, 1, 2, 2, -1, -2, -2, 1, 4, 2, 0, -3, -1, 1, 4, 2, -1, -1, -1, 3, 3, 2, -1, -1, 1, 2, 5, 1, 1, -1, 1, 3, 4, 4, 0, 1, 0, 4, 6, 4, 2, -1, 2, 4, 9, 5, 2, 0, 1, 7, 9, 10, 0, 1, 0, 7, 14, 10, 5, -5, 4, 6, 17, 14, 3, 2, -1, 13, 12, 17, 6, 5, 6, 7, 15, 10, 16, 8, 14, 7, 7, 13, 12, 25, 13, 15, 3, 10, 15, 23, 23, 13, 17, 7, 18, 18, 25, 20, 17, 19, 10, 33, 23, 28, 14, 14, 21, 26, 44, 21, 34, 14, 20, 26, 24, 50, 39, 48, 13, 20, 16, 40, 64, 46, 36, 13, 32, 28, 53, 42, 32, 56],
    #[1, 0, -1, -1, 0, 2, 2, 0, -3, -2, 1, 3, 3, -1, -3, -2, 2, 3, 2, -1, -3, 0, 2, 3, 1, -1, -2, 0, 3, 2, 2, -1, -1, 0, 2, 3, 2, 1, -2, 0, 2, 4, 4, 0, -2, -1, 4, 5, 5, 0, -3, 0, 4, 7, 7, 3, -7, -4, 5, 13, 15, 1, -12, -12, 10, 22, 19, 0, -20, -8, 11, 27, 17, -2, -15, -5, 19, 18, 14, -4, -4, 6, 18, 15, 1, 4, 1, 19, 14, 10, 7, 4, 8, 9, 23, 12, 22, 5, -6, 9, 25, 37, 18, 8, -18, 15, 37, 37, 31, 1, -6, -3, 50, 46, 48, 14, -34, -2, 38, 94, 59, 16, -46, -22, 70, 84, 90, 2, -26, -7, 66, 93, 37, 35, -9, 65],
    #[1, 1, 0, -1, -1, 1, 1, 1, 0, 0, 1, 0, -1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 1, 0, -1, 1, 0, 1, -1, -1, 0, 0, 0, 1, 0, 0, 0, -1, 1, 0, -1, 0, 0, 0, 0, -1, 0, -1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, -1, 1, -1, -1, 0, 0, 1, 0, 1, 0, 1]]
  let row (i : ℕ) := (history[i]?).getD (#[] : Array ℤ)
  have hbase : base = row 0 := by decide +kernel
  have e1 : step 9 (row 0) = row 1 := by decide +kernel
  have e2 : step 8 (row 1) = row 2 := by decide +kernel
  have e3 : step 7 (row 2) = row 3 := by decide +kernel
  have e4 : step 6 (row 3) = row 4 := by decide +kernel
  have e5 : step 5 (row 4) = row 5 := by decide +kernel
  have e6 : step 4 (row 5) = row 6 := by decide +kernel
  have e7 : step 3 (row 6) = row 7 := by decide +kernel
  have e8 : step 2 (row 7) = row 8 := by decide +kernel
  have e9 : step 1 (row 8) = row 9 := by decide +kernel
  have result : parts.foldr step base = row 9 := by
    change step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (step 8 (step 9 base)))))))) = _
    rw [hbase,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  have ok : ∀ i : Fin 136, |((row 9)[i.val]?).getD 0| ≤ 1 := by decide +kernel
  refine ⟨a, fun k j => ?_, fun k => by simp [a], fun i hi => ?_⟩
  · unfold a
    split <;> simp
  · have h := ok ⟨i,hi⟩
    change |((row 9)[i]?).getD 0| ≤ 1 at h
    rw [← result, hcorrect _ _ hi] at h
    rwa [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)]

/-- One signing satisfies both the unshifted and the shifted finite bounds. -/
theorem finite_signing135 :
    ∃ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
      (∀ i < 136, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) ∧
      ∀ m ≤ 144, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
        ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨a, hs, hz, hflat⟩ := unshifted_seed135
  refine ⟨a, hs, hz, hflat, ?_⟩
  intro m hm
  rw [coeff_X_pow_mul']
  by_cases h : 9 ≤ m
  · rw [if_pos h]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hflat (m - 9) (by omega))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rw [if_neg h]
    simp

end MathFleet.W845
