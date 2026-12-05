import W34FourTwoMatch

/-!
# The fixed positive-pair moment identity
-/

open scoped BigOperators

namespace W34FourTwoComplement

open W34Signed W34FourTwoFamily W34FourTwoMatch
open W34PackingFamily (Block)

noncomputable def centered (t : ℤ) (i : ℕ) : ℝ := (i : ℝ) - (t : ℝ) / 2

theorem centered_sum {A : Finset ℕ} {t : ℤ} {B : Block} (hB : B ∈ blocks A t) :
    (∑ i ∈ B.1, centered t i) = ∑ i ∈ B.2, centered t i := by
  obtain ⟨_, _, hp, hq, _, hs⟩ := mem_blocks.mp hB
  have hsR : (∑ i ∈ B.1, (i : ℝ)) - (∑ i ∈ B.2, (i : ℝ)) = (t : ℝ) := by
    have hcast : ((B.1.sum id : ℕ) : ℝ) - ((B.2.sum id : ℕ) : ℝ) = (t : ℝ) := by
      exact_mod_cast hs
    simpa only [Nat.cast_sum, id_eq] using hcast
  simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, hp, hq, nsmul_eq_mul]
  push_cast
  linarith

abbrev pp (A : Finset ℕ) (t : ℤ) (i j : ℕ) := through A t {i,j} ∅

theorem used_moment {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i j : ℕ} (hij : i ≠ j) (x : ℕ → ℝ)
    (hx : ∀ B ∈ blocks A t, (∑ u ∈ B.1, x u) = ∑ u ∈ B.2, x u) :
    (∑ u ∈ used false A t {i,j} ∅, x u) =
      (∑ u ∈ used true A t {i,j} ∅, x u) + ((pp A t i j).card : ℝ) * (x i + x j) := by
  have hc : ({i,j} : Finset ℕ).card + (∅ : Finset ℕ).card = 2 := by simp [Finset.card_pair hij]
  rw [sum_used hB3 t hc false x, sum_used hB3 t hc true x]
  have hterm (B : Block) (hB : B ∈ pp A t i j) :
      (∑ u ∈ remaining false {i,j} ∅ B, x u) =
        (∑ u ∈ remaining true {i,j} ∅ B, x u) + (x i + x j) := by
    obtain ⟨hb, hi, _⟩ := mem_through.mp hB
    have hs := Finset.sum_sdiff (f := x) hi
    have hfix := hx B hb
    change (∑ u ∈ B.2 \ ∅, x u) = (∑ u ∈ B.1 \ {i,j}, x u) + (x i + x j)
    rw [Finset.sdiff_empty]
    rw [Finset.sum_pair hij] at hs
    exact hfix.symm.trans hs.symm
  calc
    _ = ∑ B ∈ pp A t i j, ((∑ u ∈ remaining true {i,j} ∅ B, x u) + (x i + x j)) :=
      Finset.sum_congr rfl hterm
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, pp, mul_add]

theorem abs_sum_bound {A S : Finset ℕ} (hS : S ⊆ A) {R : ℝ} (x : ℕ → ℝ)
    (hr : ∀ i ∈ A, |x i| ≤ R) : |∑ u ∈ S, x u| ≤ (S.card : ℝ) * R := by
  calc
    _ ≤ ∑ u ∈ S, |x u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u ∈ S, R := Finset.sum_le_sum (fun i hi => hr i (hS hi))
    _ = _ := by simp

/-- The two missing lists each have card |A|-2-2n. Their signed sum difference
equals n(x_i+x_j). This yields the displayed per-pair deficit. -/
theorem pair_deficit_bound {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (x : ℕ → ℝ) {R : ℝ} (hr : ∀ u ∈ A, |x u| ≤ R)
    (hx : ∀ B ∈ blocks A t, (∑ u ∈ B.1, x u) = ∑ u ∈ B.2, x u) :
    ((A.card : ℝ) - 2) * |x i + x j| ≤
      6 * R * (((A.card : ℝ) - 2) - 2 * ((pp A t i j).card : ℝ)) := by
  let T := A \ ({i,j} : Finset ℕ)
  let U := used true A t {i,j} ∅
  let V := used false A t {i,j} ∅
  let n : ℝ := (pp A t i j).card
  have hc : ({i,j} : Finset ℕ).card + (∅ : Finset ℕ).card = 2 := by simp [Finset.card_pair hij]
  have hu : U ⊆ T := by simpa only [Finset.union_empty] using used_subset_pool true A t {i,j} ∅
  have hv : V ⊆ T := by simpa only [Finset.union_empty] using used_subset_pool false A t {i,j} ∅
  have h2 : 2 ≤ A.card := by
    have h := Finset.card_le_card (show ({i,j} : Finset ℕ) ⊆ A by
      exact Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
    rwa [Finset.card_pair hij] at h
  have htc : (T.card : ℝ) = (A.card : ℝ) - 2 := by
    have hn := pair_pool_card hi hj hij
    change ((A \ {i,j}).card : ℝ) = (A.card : ℝ) - 2
    rw [hn, Nat.cast_sub h2]
    norm_num
  have hucN : U.card = 2 * (pp A t i j).card := by
    simpa [Finset.card_pair hij] using card_used hB3 t hc true
  have hvcN : V.card = 2 * (pp A t i j).card := by
    simpa using card_used hB3 t hc false
  have huc : (U.card : ℝ) = 2*n := by
    change (U.card : ℝ) = 2*((pp A t i j).card : ℝ)
    exact_mod_cast hucN
  have hvc : (V.card : ℝ) = 2*n := by
    change (V.card : ℝ) = 2*((pp A t i j).card : ℝ)
    exact_mod_cast hvcN
  have hmc (S : Finset ℕ) (hs : S ⊆ T) (hsc : (S.card : ℝ) = 2*n) :
      ((T \ S).card : ℝ) = (A.card : ℝ) - 2 - 2*n := by
    rw [Finset.card_sdiff_of_subset hs, Nat.cast_sub (Finset.card_le_card hs), htc, hsc]
  have hU := hmc U hu huc
  have hV := hmc V hv hvc
  have hnon : 0 ≤ (A.card : ℝ) - 2 - 2*n := by rw [← hU]; positivity
  have hsumU := Finset.sum_sdiff (f := x) hu
  have hsumV := Finset.sum_sdiff (f := x) hv
  have hm := used_moment hB3 t hij x hx
  change (∑ u ∈ V, x u) = (∑ u ∈ U, x u) + n*(x i+x j) at hm
  have heq : n*(x i+x j) = (∑ u ∈ T \ U, x u) - (∑ u ∈ T \ V, x u) := by linarith
  have hboundU := abs_sum_bound (A := A)
    (show T \ U ⊆ A from Finset.sdiff_subset.trans Finset.sdiff_subset) x hr
  have hboundV := abs_sum_bound (A := A)
    (show T \ V ⊆ A from Finset.sdiff_subset.trans Finset.sdiff_subset) x hr
  rw [hU] at hboundU
  rw [hV] at hboundV
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hprod : n*|x i+x j| ≤ 2*((A.card : ℝ)-2-2*n)*R := by
    have hh : |(∑ u ∈ T \ U, x u) - (∑ u ∈ T \ V, x u)| ≤
        |∑ u ∈ T \ U, x u| + |∑ u ∈ T \ V, x u| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le (∑ u ∈ T \ U, x u) (-(∑ u ∈ T \ V, x u))
    rw [← heq, abs_mul, abs_of_nonneg hn] at hh
    linarith
  have hs : |x i+x j| ≤ 2*R := (abs_add_le _ _).trans (by linarith [hr i hi, hr j hj])
  have hh := mul_le_mul_of_nonneg_left hs hnon
  change ((A.card : ℝ) - 2) * |x i + x j| ≤ 6 * R * (((A.card : ℝ) - 2) - 2*n)
  nlinarith only [hh, hprod]

end W34FourTwoComplement
