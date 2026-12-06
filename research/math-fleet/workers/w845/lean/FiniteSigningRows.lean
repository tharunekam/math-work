import OMAStatements.S_mo_151173

/-!
A finite row certificate for the signed partition problem posed by David S. Newman,
formalized in the registered statement credited to Sudharsan Rajendiran. The
convolution argument adapts the canonical reduction's `PartitionNine.seed106`.
-/

namespace MathFleet.W845.FiniteSigningRows

open PowerSeries OMA.S_mo_151173

def choice (masks : Array ℕ) (k j : ℕ) : ℤ :=
  if 0 < j ∧ ((masks[k-1]?).getD 0).testBit (j-1) then -1 else 1

def unitRow (width : ℕ) : Array ℤ :=
  Array.ofFn fun i : Fin width => if i.val = 0 then (1 : ℤ) else 0

def convolve (width : ℕ) (masks : Array ℕ) (k : ℕ) (prev : Array ℤ) : Array ℤ :=
  Array.ofFn fun i : Fin width =>
    ∑ d ∈ Finset.range (i.val+1),
      if k ∣ d then choice masks k (d/k) * (prev[i.val-d]?).getD 0 else 0

def row (history : Array (Array ℤ)) (i : ℕ) : Array ℤ :=
  (history[i]?).getD (#[] : Array ℤ)

def Certificate (width : ℕ) (masks : Array ℕ) (history : Array (Array ℤ)) : Prop :=
  unitRow width = row history 0 ∧
  (∀ i : Fin 9, convolve width masks (9 - i.val) (row history i.val) = row history (i.val + 1)) ∧
  ∀ i : Fin width, |((row history 9)[i.val]?).getD 0| ≤ 1

private theorem correct (width : ℕ) (masks : Array ℕ) (ks : List ℕ) (i : ℕ) (hi : i < width) :
    ((ks.foldr (convolve width masks) (unitRow width))[i]?).getD 0 =
      coeff i ((ks.map fun k => signedFactor k (choice masks k)).prod) := by
  induction ks generalizing i with
  | nil => simp [unitRow, hi, coeff_one]
  | cons k ks ih =>
    simp only [List.foldr_cons, convolve, Array.getElem?_ofFn, hi, dif_pos, Option.getD_some,
      List.map_cons, List.prod_cons, coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro d hd
    simp only [signedFactor, coeff_mk]
    rw [ih (i-d) (by omega)]
    split <;> simp [signedFactor]

/-- The row identities certify the same signing in unshifted and shifted coordinates. -/
theorem of_certificate (n : ℕ) (masks : Array ℕ) (history : Array (Array ℤ))
    (hc : Certificate (n+1) masks history) :
    ∃ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
      (∀ i < n+1, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) ∧
      ∀ m ≤ n+9, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
        ({-1, 0, 1} : Set ℤ) := by
  obtain ⟨hbase, hsteps, hflat⟩ := hc
  let parts : List ℕ := [1,2,3,4,5,6,7,8,9]
  let c := convolve (n+1) masks
  have step (i : Fin 9) : c (9-i.val) (row history i.val) = row history (i.val+1) := hsteps i
  have result : parts.foldr c (unitRow (n+1)) = row history 9 := by
    change c 1 (c 2 (c 3 (c 4 (c 5 (c 6 (c 7 (c 8 (c 9 (unitRow (n+1)))))))))) = _
    rw [hbase, step 0, step 1, step 2, step 3, step 4, step 5, step 6, step 7, step 8]
  have bounded (i : ℕ) (hi : i < n+1) :
      |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (choice masks k))| ≤ 1 := by
    have h := hflat ⟨i,hi⟩
    change |((row history 9)[i]?).getD 0| ≤ 1 at h
    rw [← result] at h
    change |((parts.foldr (convolve (n+1) masks) (unitRow (n+1)))[i]?).getD 0| ≤ 1 at h
    rw [correct _ _ _ _ hi] at h
    rwa [show Finset.Icc 1 9 = parts.toFinset by decide, List.prod_toFinset _ (by decide : parts.Nodup)]
  refine ⟨choice masks, ?_, ?_, bounded, ?_⟩
  · intro k j
    unfold choice
    split <;> simp
  · intro k
    simp [choice]
  · intro m hm
    rw [coeff_X_pow_mul']
    by_cases h : 9 ≤ m
    · rw [if_pos h]
      obtain ⟨hlo,hhi⟩ := abs_le.mp (bounded (m-9) (by omega))
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · rw [if_neg h]
      simp

end MathFleet.W845.FiniteSigningRows
