import NoTwoDegree

/-! A weighted count of opposite parallel edges at a cube vertex. The
correction counts full faces twice, once for each order of their axes. -/

open Finset SimpleGraph
open scoped Classical BigOperators

noncomputable section

namespace MathFleet.W58.WeightedParallelRows

open NoTwoDegree

abbrev Cube (n : ℕ) := Fin n → Bool

def miss {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ edge H (flip x j) i = 0 then 1 else 0

def defect {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (i j : Fin n) : ℝ :=
  if i ≠ j ∧ face H x i j = 4 then 1 else 0

def missing {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (T : Finset (Fin n))
    (i : Fin n) : ℝ := ∑ j ∈ T, miss H x i j

private theorem miss_nonneg {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (i j : Fin n) : 0 ≤ miss H x i j := by
  unfold miss
  split <;> norm_num

private theorem defect_nonneg {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (i j : Fin n) : 0 ≤ defect H x i j := by
  unfold defect
  split <;> norm_num

private theorem pair_budget {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (i j : Fin n) (hij : i ≠ j) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    (hui : edge H x i = 0 → u = 0) (hvj : edge H x j = 0 → v = 0) :
    u*v ≤ u*miss H x i j + v*miss H x j i + defect H x i j := by
  have hn1 := mul_nonneg hu (miss_nonneg H x i j)
  have hn2 := mul_nonneg hv (miss_nonneg H x j i)
  have hn3 := defect_nonneg H x i j
  by_cases ha : edge H (flip x j) i = 0
  · have he : miss H x i j = 1 := if_pos ⟨hij,ha⟩
    rw [he,mul_one]
    linarith only [mul_le_mul_of_nonneg_left hv1 hu, hn2, hn3]
  by_cases hb : edge H (flip x i) j = 0
  · have he : miss H x j i = 1 := if_pos ⟨hij.symm,hb⟩
    rw [he,mul_one]
    linarith only [mul_le_mul_of_nonneg_right hu1 hv, hn1, hn3]
  by_cases hc : edge H x i = 0
  · simpa only [hui hc,zero_mul,zero_add] using add_nonneg hn2 hn3
  by_cases hd : edge H x j = 0
  · simpa only [hvj hd,mul_zero,zero_mul,add_zero] using add_nonneg hn1 hn3
  have hf : face H x i j = 4 := by
    have h1 := edge_le_one H x i
    have h2 := edge_le_one H x j
    have h3 := edge_le_one H (flip x i) j
    have h4 := edge_le_one H (flip x j) i
    unfold face
    omega
  have he : defect H x i j = 1 := if_pos ⟨hij,hf⟩
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hv1 hu, hu1, hn1, hn2]

/-- Arbitrary weights between zero and one supported on the retained
directions of the actual graph at the selected vertex. -/
theorem weighted_budget {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) (w : Fin n → ℝ) (hn : ∀ i ∈ T, 0 ≤ w i)
    (ho : ∀ i ∈ T, w i ≤ 1) (hz : ∀ i ∈ T, edge H x i = 0 → w i = 0) :
    (∑ i ∈ T, w i)^2 ≤
      (∑ i ∈ T, (w i)^2) + 2*(∑ i ∈ T, w i * missing H x T i) +
        ∑ i ∈ T, ∑ j ∈ T, defect H x i j := by
  let c (i j : Fin n) := w i * miss H x i j
  have hp (i : Fin n) (hi : i ∈ T) (j : Fin n) (hj : j ∈ T) :
      w i * w j ≤ ((if i = j then (w i)^2 else 0) + c i j + c j i + defect H x i j) := by
    by_cases he : i = j
    · subst j
      simp [c,miss,defect,pow_two]
    · rw [if_neg he,zero_add]
      exact pair_budget H x i j he _ _ (hn i hi) (hn j hj) (ho i hi) (ho j hj)
        (hz i hi) (hz j hj)
  have hs := Finset.sum_le_sum (s := T) (fun i hi =>
    Finset.sum_le_sum (s := T) (fun j hj => hp i hi j hj))
  have hprod : (∑ i ∈ T, w i)^2 = ∑ i ∈ T, ∑ j ∈ T, w i * w j := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  have hdiag : (∑ i ∈ T, ∑ j ∈ T, if i = j then (w i)^2 else 0) =
      ∑ i ∈ T, (w i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi]
  have hswap : (∑ i ∈ T, ∑ j ∈ T, c j i) = ∑ i ∈ T, ∑ j ∈ T, c i j :=
    Finset.sum_comm
  have hcost : (∑ i ∈ T, ∑ j ∈ T, c i j) = ∑ i ∈ T, w i * missing H x T i := by
    simp only [c,missing,Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hs
  rw [hdiag,hswap,hcost,← hprod] at hs
  linarith only [hs]

/-- The same budget with zero correction for a square-free cube graph. -/
theorem square_free_budget {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (hf : ¬ cycleGraph 4 ⊑ H)
    (T : Finset (Fin n)) (w : Fin n → ℝ) (hn : ∀ i ∈ T, 0 ≤ w i)
    (ho : ∀ i ∈ T, w i ≤ 1) (hz : ∀ i ∈ T, edge H x i = 0 → w i = 0) :
    (∑ i ∈ T, w i)^2 ≤ (∑ i ∈ T, (w i)^2) + 2*(∑ i ∈ T, w i * missing H x T i) := by
  have hzero (i j : Fin n) : defect H x i j = 0 := by
    apply if_neg
    rintro ⟨hne,he⟩
    have hh := face_le_three H hf x hne
    omega
  simpa only [hzero,Finset.sum_const_zero,add_zero] using weighted_budget H x T w hn ho hz

/-- Number of other partners in the selected direction set. -/
def partnerCount {n : ℕ} (T : Finset (Fin n)) : ℝ := (T.card : ℝ) - 1

private theorem missing_nonneg {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) (i : Fin n) : 0 ≤ missing H x T i :=
  Finset.sum_nonneg (fun j _ => miss_nonneg H x i j)

private theorem missing_le {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) {i : Fin n} (hi : i ∈ T) : missing H x T i ≤ partnerCount T := by
  have hself : miss H x i i = 0 := by simp [miss]
  have he : missing H x T i = ∑ j ∈ T.erase i, miss H x i j := by
    simpa only [missing,hself,add_zero] using (Finset.sum_erase_add T (miss H x i) hi).symm
  have hcard : ((T.erase i).card : ℝ) + 1 = (T.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hi
  calc
    missing H x T i = ∑ j ∈ T.erase i, miss H x i j := he
    _ ≤ ∑ _j ∈ T.erase i, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold miss
      split <;> norm_num
    _ = ((T.erase i).card : ℝ) := by simp
    _ = partnerCount T := by unfold partnerCount; linarith only [hcard]

/-- Fraction of far parallel edges present, with weight zero if the root
edge in the marked direction is missing. -/
def aligned {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n) (T : Finset (Fin n))
    (i : Fin n) : ℝ :=
  if edge H x i = 0 then 0 else 1 - missing H x T i / partnerCount T

/-- The exact pointwise moment inequality, in a form with no division outside
the definition of the parallel weights. The last sum is zero on a square-free graph. -/
theorem vertex_budget {n : ℕ} (H : SimpleGraph (Cube n)) (x : Cube n)
    (T : Finset (Fin n)) (hT : 2 ≤ T.card) :
    partnerCount T * (∑ i ∈ T, aligned H x T i)^2 ≤
      partnerCount T * (∑ i ∈ T, aligned H x T i) +
      (2 * partnerCount T - 1) * (∑ i ∈ T, aligned H x T i * missing H x T i) +
      partnerCount T * (∑ i ∈ T, ∑ j ∈ T, defect H x i j) := by
  let w := aligned H x T
  let k := partnerCount T
  have hk : 0 < k := by
    have hreal : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hT
    dsimp [k,partnerCount]
    linarith only [hreal]
  have hw (i : Fin n) :
      w i = if edge H x i = 0 then 0 else 1 - missing H x T i / k := rfl
  have hn (i : Fin n) (hi : i ∈ T) : 0 ≤ w i := by
    rw [hw]
    split
    · exact le_rfl
    · apply sub_nonneg.mpr
      apply (div_le_iff₀ hk).mpr
      simpa only [one_mul] using missing_le H x T hi
  have ho (i : Fin n) (_hi : i ∈ T) : w i ≤ 1 := by
    rw [hw]
    split
    · norm_num
    · have h := div_nonneg (missing_nonneg H x T i) hk.le
      linarith only [h]
  have hz (i : Fin n) (_hi : i ∈ T) (he : edge H x i = 0) : w i = 0 := by
    rw [hw,if_pos he]
  have hrow (i : Fin n) : k*(w i)^2 = k*w i - w i*missing H x T i := by
    rw [hw]
    split
    · ring
    · field_simp [ne_of_gt hk]
  have hsum : k*(∑ i ∈ T, (w i)^2) =
      k*(∑ i ∈ T, w i) - ∑ i ∈ T, w i*missing H x T i := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => hrow i)
  have hb := mul_le_mul_of_nonneg_left (weighted_budget H x T w hn ho hz) hk.le
  rw [mul_add,mul_add,hsum] at hb
  change k*(∑ i ∈ T, w i)^2 ≤ k*(∑ i ∈ T, w i) +
    (2*k-1)*(∑ i ∈ T, w i*missing H x T i) + k*(∑ i ∈ T, ∑ j ∈ T, defect H x i j)
  linarith only [hb]

#print axioms vertex_budget
#print axioms weighted_budget
#print axioms square_free_budget

end MathFleet.W58.WeightedParallelRows
