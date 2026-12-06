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
    have e0 : c 9 (row history 0) = row history 1 := step (0 : Fin 9)
    have e1 : c 8 (row history 1) = row history 2 := step (1 : Fin 9)
    have e2 : c 7 (row history 2) = row history 3 := step (2 : Fin 9)
    have e3 : c 6 (row history 3) = row history 4 := step (3 : Fin 9)
    have e4 : c 5 (row history 4) = row history 5 := step (4 : Fin 9)
    have e5 : c 4 (row history 5) = row history 6 := step (5 : Fin 9)
    have e6 : c 3 (row history 6) = row history 7 := step (6 : Fin 9)
    have e7 : c 2 (row history 7) = row history 8 := step (7 : Fin 9)
    have e8 : c 1 (row history 8) = row history 9 := step (8 : Fin 9)
    rw [hbase, e0, e1, e2, e3, e4, e5, e6, e7, e8]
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

namespace MathFleet.W845

open PowerSeries OMA.S_mo_151173

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Finite kernel certificate from the W845 search begun with @grigiq's degree-112 seed. -/
theorem finite_signing136 :
    ∃ a : ℕ → ℕ → ℤ, (∀ k j, a k j = 1 ∨ a k j = -1) ∧ (∀ k, a k 0 = 1) ∧
      (∀ i < 137, |coeff i (∏ k ∈ Finset.Icc 1 9, signedFactor k (a k))| ≤ 1) ∧
      ∀ m ≤ 145, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (a k)) ∈
        ({-1, 0, 1} : Set ℤ) := by
  let masks : Array ℕ := #[27782540807622650924042051897609218420704,39350821931678258517,14073843192393,12666442421,19464960,2355200,346240,101705,19045]
  let history : Array (Array ℤ) := #[#[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    #[1, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, 1, 0, 0, 1, -1, -1, -1, 1, -1, -1, 0, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 0, -1, -1, -1, 1, -1, -1, -1, 0, 2, 1, 1, 1, 1, 1, -1, 0, -2, -2, -1, -1, 1, -1, 1, 0, 2, 2, 2, 1, -1, -1, -1, 0, 2, -2, -2, -2, 1, 1, -1, 2, -2, -2, 2, 2, 0, -1, 1, 2, 0, 2, 2, -2, 0, 2, -1, -2, 0, 0, -2, -2, 0, -2, 0, 0],
    #[1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 1, -1, 0, 1, 1, 0, 0, 1, -1, 0, 2, 0, -1, -1, 1, -1, 0, 2, -1, -2, 0, 2, 0, 0, 2, -1, -1, 1, 3, -1, -1, 3, -1, -1, 2, 2, -2, -2, 4, -2, -2, 2, -1, -3, -1, 5, -1, -1, 3, 0, 0, 2, 6, -2, -2, 4, -1, -1, -2, 3, -5, -3, 5, -2, -2, -1, 3, 1, 0, 8, -3, -1, 0, 4, 1, -2, 2, -4, -2, 3, 3, 0, -6, 4, -2, 2, 2, -2, -3, -5, 4, 2, 0, 2, -4, 4, 0, 7, 6, 0, -2, 0, 2, -4, 0, 3, -6, -6, 0, 4, -6, 0, 7, -1, 0, 2, 8, -4, 0, 9, -1, -2, 0],
    #[1, 0, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 1, 1, 0, -2, 0, 1, 2, 1, 0, -1, -1, 1, 4, 1, -1, -2, 0, 0, 4, 3, -2, -4, 0, 2, 4, 3, 0, -5, -1, 3, 7, 2, -1, -2, -2, 2, 9, 4, -3, -4, 2, 0, 7, 6, -4, -7, 1, 5, 6, 5, -1, -7, 1, 7, 12, 3, -3, -3, 0, 6, 10, 6, -8, -6, 5, 4, 6, 5, -5, -5, 5, 12, 3, 2, -3, 1, 6, 10, 5, -2, -7, 6, 9, 8, -3, 2, -9, 6, 13, 6, -10, -3, -3, 10, 11, 10, -14, -3, -1, 21, 17, 6, -14, -3, -3, 19, 19, 7, -26, -5, -3, 15, 15, 9, -23, -10, 3, 19, 15, 11, -19, -5, 4, 25, 15],
    #[1, 0, 0, 0, 0, 1, 1, 1, -1, -1, 1, 1, 2, 0, -1, -1, 1, 3, 2, 0, -1, 0, 2, 3, 4, 0, -1, 0, 3, 4, 4, 2, -2, -1, 4, 6, 6, 1, -1, -1, 5, 9, 8, 1, -2, 1, 7, 10, 10, 2, -2, 1, 10, 12, 11, 6, -3, 1, 11, 16, 16, 4, 0, -2, 13, 23, 18, 7, -5, 2, 17, 26, 23, 5, -4, 3, 23, 29, 21, 9, -4, 8, 24, 33, 22, 6, 5, 7, 27, 34, 21, 13, 0, 17, 27, 33, 26, 12, 8, 15, 32, 36, 20, 19, 8, 22, 29, 38, 23, 13, 15, 20, 37, 35, 21, 24, 5, 32, 36, 46, 24, 16, 21, 23, 47, 49, 17, 15, 10, 42, 42, 46, 14, 3, 22, 51, 59],
    #[1, 0, 0, 0, -1, 1, 1, 1, 0, -2, 0, 0, 2, 2, -1, -1, -1, 1, 3, 1, 0, -1, -1, 2, 2, 1, 0, -2, 1, 1, 2, 2, -1, 0, 0, 2, 3, 1, 1, -1, 0, 2, 3, 2, 0, -1, 0, 2, 4, 3, 0, -1, 0, 3, 5, 5, -1, -2, 0, 1, 11, 4, 0, -3, -6, 9, 8, 10, 1, -11, 1, 4, 14, 12, -5, -5, -3, 7, 16, 6, -1, -3, -2, 13, 9, 3, 3, -4, 6, 9, 4, 7, -4, 4, 7, 2, 12, 4, 1, 5, 0, 10, 9, 8, 4, -4, 0, 10, 15, 11, -3, -10, 2, 12, 26, 24, -21, -12, -4, 20, 45, 12, -9, -37, -12, 41, 30, 26, -24, -37, 0, 26, 40, 10, -28, -13, 3],
    #[1, 0, 0, -1, -1, 1, 2, 2, -1, -2, -2, 1, 4, 2, 0, -3, -1, 1, 4, 2, -1, -1, -1, 3, 3, 2, -1, -1, 1, 2, 5, 1, 1, -1, 1, 3, 4, 4, 0, 1, 0, 4, 6, 4, 2, -1, 2, 4, 9, 5, 2, 0, 1, 7, 9, 10, 0, 1, 0, 7, 16, 10, 5, -7, 2, 8, 21, 18, -1, -2, -5, 17, 22, 19, 2, -5, 6, 13, 27, 12, 6, 2, 12, 19, 15, 15, 2, 19, 15, 21, 13, 10, 13, 15, 23, 13, 23, 17, 16, 14, 13, 20, 27, 33, 10, 17, 7, 30, 36, 30, 13, -4, 26, 29, 62, 34, -6, -4, 2, 68, 61, 56, -17, -26, 22, 48, 92, 34, -8, -17, 24, 64, 53, 36, -22, 28, 37],
    #[1, 0, -1, -1, 0, 2, 2, 0, -3, -2, 1, 3, 3, -1, -3, -2, 2, 3, 2, -1, -3, 0, 2, 3, 1, -1, -2, 0, 3, 2, 2, -1, -1, 0, 2, 3, 2, 1, -2, 0, 2, 4, 4, 0, -2, -1, 4, 5, 5, 0, -3, 0, 4, 7, 7, 3, -7, -4, 5, 13, 15, 1, -12, -12, 10, 22, 19, 0, -20, -8, 11, 27, 17, -2, -15, -5, 19, 18, 14, -4, -4, 6, 18, 15, 1, 4, 1, 19, 14, 10, 7, 6, 8, 5, 21, 14, 26, 9, -6, -1, 19, 41, 28, 16, -22, 3, 27, 45, 43, 7, -12, -19, 48, 56, 62, 12, -48, -14, 44, 116, 63, 4, -68, -26, 90, 106, 90, -24, -46, -3, 94, 109, 31, 13, -25, 77, 82],
    #[1, 1, 0, -1, -1, 1, 1, 1, 0, 0, 1, 0, -1, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 1, 0, 0, 0, -1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 1, 0, 0, -1, 0, 1, 1, -1, -1, 1, 1, 1, 0, -1, 1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 0, 0, -1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, -1, -1, 1, 1, -1, 0, 0, 1, 0, 1, 0, -1, -1]]
  apply FiniteSigningRows.of_certificate 136 masks history
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · decide +kernel

end MathFleet.W845
