import WeightedParallelRows

/-! Global opposite-edge counts for an arbitrary set of directions of a Boolean cube. -/

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.ParallelRowVariance

open NoTwoDegree WeightedParallelRows

def volume (n : ℕ) : ℝ := Fintype.card (Cube n)

def rowMass {n : ℕ} (H : SimpleGraph (Cube n)) (i : Fin n) : ℝ :=
  ∑ x : Cube n, (NoTwoDegree.edge H x i : ℝ)

def positiveSurplus {n : ℕ} (H : SimpleGraph (Cube n)) (T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ T, max 0 (2 * rowMass H i - volume n)

def rowVariance {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  let z := missing H x T i / partnerCount T
  z * (1 - z)

private theorem positive_partners {n : ℕ} {T : Finset (Fin n)} (hT : 2 ≤ T.card) :
    0 < partnerCount T := by
  have h : (2 : ℝ) ≤ T.card := by exact_mod_cast hT
  unfold partnerCount
  linarith only [h]

private theorem erase_card {n : ℕ} (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) :
    ((T.erase i).card : ℝ) = partnerCount T := by
  have h : ((T.erase i).card : ℝ) + 1 = T.card := by
    exact_mod_cast Finset.card_erase_add_one hi
  unfold partnerCount
  linarith only [h]

private theorem mass_flip {n : ℕ} (H : SimpleGraph (Cube n)) (i j : Fin n) :
    (∑ x : Cube n, (NoTwoDegree.edge H (flip x j) i : ℝ)) = rowMass H i := by
  let e : Cube n ≃ Cube n :=
    { toFun := fun x => flip x j
      invFun := fun x => flip x j
      left_inv := fun x => flip_twice x j
      right_inv := fun x => flip_twice x j }
  exact Equiv.sum_comp e (fun x => (NoTwoDegree.edge H x i : ℝ))

private theorem miss_as_complement {n : ℕ} (H : SimpleGraph (Cube n))
    (x : Cube n) {i j : Fin n} (hne : i ≠ j) :
    miss H x i j = 1 - (NoTwoDegree.edge H (flip x j) i : ℝ) := by
  have hb := edge_le_one H (flip x j) i
  by_cases h : NoTwoDegree.edge H (flip x j) i = 0
  · simp [miss, hne, h]
  · have he : NoTwoDegree.edge H (flip x j) i = 1 := by omega
    simp [miss, hne, he]

private theorem erase_missing {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) :
    missing H x T i = ∑ j ∈ T.erase i, miss H x i j := by
  have hself : miss H x i i = 0 := by simp [miss]
  simpa only [missing, hself, add_zero] using (Finset.sum_erase_add T (miss H x i) hi).symm

private theorem missing_bounds {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) :
    0 ≤ missing H x T i ∧ missing H x T i ≤ partnerCount T := by
  rw [erase_missing H x T hi, ← erase_card T hi]
  constructor
  · exact Finset.sum_nonneg (fun j _ => by unfold miss; split <;> norm_num)
  · calc
      (∑ j ∈ T.erase i, miss H x i j) ≤ ∑ _j ∈ T.erase i, (1 : ℝ) := by
        exact Finset.sum_le_sum (fun j _ => by unfold miss; split <;> norm_num)
      _ = _ := by simp

/-- The missing parallel partners have the same marginal as the missing root edges. -/
theorem total_missing {n : ℕ} (H : SimpleGraph (Cube n)) (T : Finset (Fin n))
    {i : Fin n} (hi : i ∈ T) :
    (∑ x : Cube n, missing H x T i) = partnerCount T * (volume n - rowMass H i) := by
  simp_rw [erase_missing H _ T hi]
  rw [Finset.sum_comm]
  calc
    (∑ j ∈ T.erase i, ∑ x : Cube n, miss H x i j) =
        ∑ _j ∈ T.erase i, (volume n - rowMass H i) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [miss_as_complement H _ hne, Finset.sum_sub_distrib, mass_flip, volume]
    _ = _ := by simp [erase_card T hi, nsmul_eq_mul]

/-- The signed excess of one direction is a lower bound for its mean parallel mass. -/
theorem row_surplus_le {n : ℕ} (H : SimpleGraph (Cube n)) (T : Finset (Fin n))
    (hT : 2 ≤ T.card) {i : Fin n} (hi : i ∈ T) :
    max 0 (2 * rowMass H i - volume n) ≤ ∑ x : Cube n, aligned H x T i := by
  have hk := positive_partners hT
  have hlow (x : Cube n) :
      (NoTwoDegree.edge H x i : ℝ) - missing H x T i / partnerCount T ≤ aligned H x T i := by
    by_cases h : NoTwoDegree.edge H x i = 0
    · simp only [aligned, h, if_pos (rfl : (0 : ℕ) = 0), Nat.cast_zero, zero_sub]
      exact neg_nonpos.mpr (div_nonneg (missing_bounds H x T hi).1 hk.le)
    · have hb := edge_le_one H x i
      have he : NoTwoDegree.edge H x i = 1 := by omega
      simp [aligned, he]
  apply max_le
  · apply Finset.sum_nonneg
    intro x _
    unfold aligned
    split
    · exact le_rfl
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hk).mpr
      simpa only [one_mul] using (missing_bounds H x T hi).2
  · have ht : (∑ x : Cube n, missing H x T i) / partnerCount T = volume n - rowMass H i := by
      rw [total_missing H T hi]
      field_simp [hk.ne'] <;> ring
    calc
      2 * rowMass H i - volume n =
          rowMass H i - (∑ x : Cube n, missing H x T i) / partnerCount T := by
        rw [ht]
        ring
      _ = ∑ x : Cube n, ((NoTwoDegree.edge H x i : ℝ) - missing H x T i / partnerCount T) := by
        simp only [rowMass, Finset.sum_sub_distrib, Finset.sum_div]
      _ ≤ _ := Finset.sum_le_sum (fun x _ => hlow x)

private theorem local_cost {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) (hT : 2 ≤ T.card) {i : Fin n} (hi : i ∈ T) :
    aligned H x T i * missing H x T i ≤ partnerCount T * rowVariance H x T i := by
  have hk := positive_partners hT
  have hm := missing_bounds H x T hi
  have hpos : 0 ≤ 1 - missing H x T i / partnerCount T := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hk).mpr
    simpa only [one_mul] using hm.2
  have hid : partnerCount T * rowVariance H x T i =
      (1 - missing H x T i / partnerCount T) * missing H x T i := by
    unfold rowVariance
    field_simp [hk.ne'] <;> ring
  rw [hid]
  unfold aligned
  split
  · rw [zero_mul]
    exact mul_nonneg hpos hm.1
  · exact le_rfl

/-- A two-sample discrepancy of the actual opposite parallel edges. -/
def flipDifference {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j l : Fin n) : ℝ :=
  ((NoTwoDegree.edge H (flip x j) i : ℝ) - (NoTwoDegree.edge H (flip x l) i : ℝ))^2

/-- The variance term counts the disagreements between two independent partner
directions. This is the physical-space version of the individual-row Fourier energy. -/
theorem resampling_variance {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) (hT : 2 ≤ T.card) {i : Fin n} (hi : i ∈ T) :
    (2 * (partnerCount T)^2) * rowVariance H x T i =
      ∑ j ∈ T.erase i, ∑ l ∈ T.erase i, flipDifference H x i j l := by
  let S := T.erase i
  let m (j : Fin n) := miss H x i j
  have hk := positive_partners hT
  have hm : (∑ j ∈ S, m j) = missing H x T i := (erase_missing H x T hi).symm
  have hc : (∑ j ∈ S, (1 - m j)) = partnerCount T - missing H x T i := by
    rw [Finset.sum_sub_distrib, hm]
    simp [S, erase_card T hi]
  have esq (j : Fin n) : ((NoTwoDegree.edge H (flip x j) i : ℝ))^2 =
      (NoTwoDegree.edge H (flip x j) i : ℝ) := by
    unfold NoTwoDegree.edge
    split <;> norm_num
  have hp (j : Fin n) (hj : j ∈ S) (l : Fin n) (hl : l ∈ S) :
      flipDifference H x i j l = m j*(1-m l) + m l*(1-m j) := by
    have h1 : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have h2 : i ≠ l := (Finset.mem_erase.mp hl).1.symm
    dsimp only [flipDifference,m]
    rw [miss_as_complement H x h1, miss_as_complement H x h2]
    nlinarith only [esq j, esq l]
  have hh :
      (∑ j ∈ S, ∑ l ∈ S, flipDifference H x i j l) =
      2 * (∑ j ∈ S, m j) * (∑ l ∈ S, (1 - m l)) := by
    calc
      _ = ∑ j ∈ S, ∑ l ∈ S, (m j*(1-m l) + m l*(1-m j)) := by
        exact Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun l hl => hp j hj l hl))
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
  change (2 * (partnerCount T)^2) * rowVariance H x T i =
    ∑ j ∈ S, ∑ l ∈ S, flipDifference H x i j l
  rw [hh, hm, hc]
  unfold rowVariance
  field_simp [hk.ne'] <;> ring

/-- The unnormalized signed excess forces positive parallel-row variance, with an
explicit full-square correction for an arbitrary graph. Taking a square-free graph
makes the last double sum zero. -/
theorem variance_bound {n : ℕ} (H : SimpleGraph (Cube n)) (T : Finset (Fin n))
    (hT : 2 ≤ T.card) :
    positiveSurplus H T * max 0 (positiveSurplus H T - volume n) ≤
      volume n * ((2 * partnerCount T - 1) *
        (∑ x : Cube n, ∑ i ∈ T, rowVariance H x T i) +
        ∑ x : Cube n, ∑ i ∈ T, ∑ j ∈ T, defect H x i j) := by
  let k := partnerCount T
  let N := volume n
  let P := positiveSurplus H T
  let R (x : Cube n) := ∑ i ∈ T, aligned H x T i
  let V (x : Cube n) := ∑ i ∈ T, rowVariance H x T i
  let D (x : Cube n) := ∑ i ∈ T, ∑ j ∈ T, defect H x i j
  let W := ∑ x : Cube n, R x
  have hk : 0 < k := positive_partners hT
  have k1 : 0 ≤ 2*k-1 := by
    have ht : (2 : ℝ) ≤ T.card := by exact_mod_cast hT
    dsimp [k, partnerCount]
    linarith only [ht]
  have hN : 0 ≤ N := by dsimp [N, volume]; positivity
  have hV (x : Cube n) : 0 ≤ V x := by
    apply Finset.sum_nonneg
    intro i hi
    have hm := missing_bounds H x T hi
    have ht : missing H x T i / k ≤ 1 := by
      apply (div_le_iff₀ hk).mpr
      simpa only [one_mul] using hm.2
    exact mul_nonneg (div_nonneg hm.1 hk.le) (sub_nonneg.mpr ht)
  have hD (x : Cube n) : 0 ≤ D x := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    unfold defect
    split <;> norm_num
  have hp : P ≤ W := by
    calc
      P ≤ ∑ i ∈ T, ∑ x : Cube n, aligned H x T i :=
        Finset.sum_le_sum (fun i hi => row_surplus_le H T hT hi)
      _ = W := Finset.sum_comm
  have hx (x : Cube n) : (R x)^2 ≤ R x + (2*k-1)*V x + D x := by
    have hc : (∑ i ∈ T, aligned H x T i * missing H x T i) ≤ k * V x := by
      calc
        _ ≤ ∑ i ∈ T, k * rowVariance H x T i :=
          Finset.sum_le_sum (fun i hi => local_cost H x T hT hi)
        _ = _ := (Finset.mul_sum ..).symm
    have hc' := mul_le_mul_of_nonneg_left hc k1
    have hstart := vertex_budget H x T hT
    change k * (R x)^2 ≤ k * R x +
      (2*k-1) * (∑ i ∈ T, aligned H x T i * missing H x T i) + k * D x at hstart
    have hh : k * (R x)^2 ≤ k * (R x + (2*k-1)*V x + D x) := by
      linarith only [hstart,hc']
    by_contra! h
    exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left h hk)
  have hsum : (∑ x : Cube n, (R x)^2) ≤ W + (2*k-1)*(∑ x : Cube n, V x) +
      ∑ x : Cube n, D x := by
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, W] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset (Cube n))) (fun x _ => hx x))
  have hcs : W^2 ≤ N * (∑ x : Cube n, (R x)^2) := by
    simpa [W,N,volume] using
      (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n))
        (fun _ => (1 : ℝ)) R)
  have hglob := hcs.trans (mul_le_mul_of_nonneg_left hsum hN)
  change P * max 0 (P-N) ≤ N * ((2*k-1)*(∑ x : Cube n, V x) + ∑ x : Cube n, D x)
  by_cases h : P ≤ N
  · rw [max_eq_left (sub_nonpos.mpr h), mul_zero]
    exact mul_nonneg hN (add_nonneg
      (mul_nonneg k1 (Finset.sum_nonneg (fun x _ => hV x)))
      (Finset.sum_nonneg (fun x _ => hD x)))
  · rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
    have hmult : 0 ≤ (W-P)*(W+P-N) := mul_nonneg (sub_nonneg.mpr hp)
      (by linarith only [hp, hN, le_of_not_ge h])
    nlinarith only [hglob, hmult]

/-- Exact finite signed-surplus bound for square-free graphs on any chosen direction set. -/
theorem square_free_variance_bound {n : ℕ} (H : SimpleGraph (Cube n))
    (hf : ¬ cycleGraph 4 ⊑ H) (T : Finset (Fin n)) (hT : 2 ≤ T.card) :
    positiveSurplus H T * max 0 (positiveSurplus H T - volume n) ≤
      volume n * ((2 * partnerCount T - 1) *
        (∑ x : Cube n, ∑ i ∈ T, rowVariance H x T i)) := by
  have hz (x : Cube n) (i j : Fin n) : defect H x i j = 0 := by
    apply if_neg
    rintro ⟨hne, he⟩
    have hh := face_le_three H hf x hne
    omega
  simpa only [hz, Finset.sum_const_zero, add_zero] using variance_bound H T hT

#print axioms total_missing
#print axioms resampling_variance
#print axioms row_surplus_le
#print axioms variance_bound
#print axioms square_free_variance_bound

end MathFleet.W58.ParallelRowVariance
