
/-!
# Finite and conditional asymptotic consequences of curvature variance

The asymptotic conclusion is an upper-density conclusion only. Empty cube
graphs have zero curvature variance, so convergence of the actual density
to one half is not asserted. The explicit little-o premise is on the
unnormalized sum of pair variances; it is equivalent asymptotically to
vanishing average pair variance.
-/

namespace MathFleet.W33.DirectionalCurvature

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open Filter Asymptotics
open scoped BigOperators Classical SimpleGraph Topology

variable {n : ℕ}

noncomputable def averageCurvatureVariance (s : Fin n → Cube n → ℝ) : ℝ :=
  2 * curvatureVariance s / ((n : ℝ) * ((n : ℝ) - 1))

lemma nonneg_cubic_le_sqrt_add_root (d M V : ℝ)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hcube : M ^ 3 ≤ d * (M + V)) :
    M ≤ Real.sqrt d + (d * V) ^ (1 / (3 : ℝ)) := by
  let r : ℝ := Real.sqrt d
  let t : ℝ := (d * V) ^ (1 / (3 : ℝ))
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = d := Real.sq_sqrt hd
  have hdV : 0 ≤ d * V := mul_nonneg hd hV
  have ht : 0 ≤ t := Real.rpow_nonneg hdV _
  have ht3 : t ^ 3 = d * V := by
    dsimp only [t]
    simpa only [Nat.cast_ofNat, one_div] using
      (Real.rpow_inv_natCast_pow (n := 3) hdV (by decide : (3 : ℕ) ≠ 0))
  change M ≤ r + t
  by_cases hMr : M ≤ r
  · linarith
  · have hdiff : 0 ≤ M - r := by linarith
    have hlast : 0 ≤ 3 * M - r := by linarith
    have hfac : 0 ≤ r * (M - r) * (3 * M - r) :=
      mul_nonneg (mul_nonneg hr hdiff) hlast
    have hid : M ^ 3 - d * M - (M - r) ^ 3 = r * (M - r) * (3 * M - r) := by
      rw [← hr2]
      ring
    have hpow : (M - r) ^ 3 ≤ t ^ 3 := by
      nlinarith only [hcube, hfac, hid, ht3]
    have hle := (pow_le_pow_iff_left₀ hdiff ht (by decide : (3 : ℕ) ≠ 0)).mp hpow
    linarith

lemma signMean_le_one (s : Fin n → Cube n → ℝ)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (i : Fin n) : signMean s i ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  unfold signMean
  apply (div_le_iff₀ hN).2
  calc
    (∑ v : Cube n, s i v) ≤ ∑ _v : Cube n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      rcases sq_eq_one_iff.mp (hsq i v) with h | h <;> rw [h] <;> norm_num
    _ = 1 * (Fintype.card (Cube n) : ℝ) := by simp

lemma positiveMean_le_one (s : Fin n → Cube n → ℝ)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (i : Fin n) : positiveMean s i ≤ 1 :=
  max_le (signMean_le_one s hsq i) (by norm_num)

lemma sum_positiveMean_le_card (s : Fin n → Cube n → ℝ)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) :
    (∑ i : Fin n, positiveMean s i) ≤ (n : ℝ) := by
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => positiveMean_le_one s hsq i
    _ = (n : ℝ) := by simp

lemma sum_signMean_le_positiveMean (s : Fin n → Cube n → ℝ) :
    (∑ i : Fin n, signMean s i) ≤ ∑ i : Fin n, positiveMean s i :=
  Finset.sum_le_sum fun i _ => le_max_left _ _

theorem edge_count_le_curvatureVariance (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n)
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (H.edgeSet.ncard : ℝ) ≤
      ((n : ℝ) + Real.sqrt (n : ℝ) +
        ((n : ℝ) * curvatureVariance (edgeSign H)) ^ (1 / (3 : ℝ))) * (2 : ℝ) ^ n / 4 := by
  have hM := nonneg_cubic_le_sqrt_add_root (n : ℝ)
    (∑ i : Fin n, positiveMean (edgeSign H) i) (curvatureVariance (edgeSign H))
    (Nat.cast_nonneg n)
    (Finset.sum_nonneg fun i _ => positiveMean_nonneg (edgeSign H) i)
    (curvatureVariance_nonneg (edgeSign H)) (positiveMean_sum_cube_le H hfree)
  have h := (sum_signMean_le_positiveMean (edgeSign H)).trans hM
  rw [sum_signMean_edgeSign H hH] at h
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hdev := (div_le_iff₀ hN).mp h
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hdev
  linarith

theorem positiveMean_ratio_cube_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (hn : 0 < n) :
    ((∑ i : Fin n, positiveMean (edgeSign H) i) / (n : ℝ)) ^ 3 ≤
      1 / (n : ℝ) + curvatureVariance (edgeSign H) / (n : ℝ) ^ 2 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcard := sum_positiveMean_le_card (edgeSign H) (edgeSign_sq H)
  have hsum :
      (∑ i : Fin n, positiveMean (edgeSign H) i) + curvatureVariance (edgeSign H) ≤
        (n : ℝ) + curvatureVariance (edgeSign H) := by linarith
  have hcube := (positiveMean_sum_cube_le H hfree).trans
    (mul_le_mul_of_nonneg_left hsum hnR.le)
  calc
    _ = (∑ i : Fin n, positiveMean (edgeSign H) i) ^ 3 / (n : ℝ) ^ 3 := div_pow _ _ _
    _ ≤ ((n : ℝ) * ((n : ℝ) + curvatureVariance (edgeSign H))) / (n : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right hcube (pow_nonneg hnR.le 3)
    _ = _ := by
      field_simp [ne_of_gt hnR] <;> ring

theorem eventually_positiveMean_ratio_lt_of_curvatureVariance_isLittleO
    (H : (n : ℕ) → SimpleGraph (Cube n))
    (hfree : ∀ n, ¬ SimpleGraph.cycleGraph 4 ⊑ H n)
    (hsmall : (fun n : ℕ => curvatureVariance (edgeSign (H n))) =o[atTop]
      (fun n => (n : ℝ) ^ 2)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ i : Fin n, positiveMean (edgeSign (H n)) i) / (n : ℝ) < ε := by
  have hratio : Tendsto
      (fun n : ℕ => curvatureVariance (edgeSign (H n)) / (n : ℝ) ^ 2)
      atTop (𝓝 (0 : ℝ)) := hsmall.tendsto_div_nhds_zero
  have hfirst : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hupper : Tendsto
      (fun n : ℕ => 1 / (n : ℝ) + curvatureVariance (edgeSign (H n)) / (n : ℝ) ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using hfirst.add hratio
  have hlt : ∀ᶠ n : ℕ in atTop,
      1 / (n : ℝ) + curvatureVariance (edgeSign (H n)) / (n : ℝ) ^ 2 < ε ^ 3 :=
    hupper.eventually (Iio_mem_nhds (pow_pos hε 3))
  filter_upwards [hlt, eventually_ge_atTop 1] with n hlt hn
  have hnonneg : 0 ≤ (∑ i : Fin n, positiveMean (edgeSign (H n)) i) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun i _ => positiveMean_nonneg (edgeSign (H n)) i)
      (Nat.cast_nonneg n)
  have hpow := (positiveMean_ratio_cube_le (H n) (hfree n) (by omega)).trans_lt hlt
  exact (pow_lt_pow_iff_left₀ hnonneg hε.le (by decide : (3 : ℕ) ≠ 0)).mp hpow

theorem eventually_edge_count_lt_half_add_of_curvatureVariance_isLittleO
    (H : (n : ℕ) → SimpleGraph (Cube n))
    (hH : ∀ n, H n ≤ SimpleGraph.hypercube n)
    (hfree : ∀ n, ¬ SimpleGraph.cycleGraph 4 ⊑ H n)
    (hsmall : (fun n : ℕ => curvatureVariance (edgeSign (H n))) =o[atTop]
      (fun n => (n : ℝ) ^ 2)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((H n).edgeSet.ncard : ℝ) < (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by
  have hsmallMean := eventually_positiveMean_ratio_lt_of_curvatureVariance_isLittleO
    H hfree hsmall (2 * ε) (by positivity)
  filter_upwards [hsmallMean, eventually_ge_atTop 1] with n hsmallMean hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsum := sum_signMean_le_positiveMean (edgeSign (H n))
  have hmean : (∑ i : Fin n, signMean (edgeSign (H n)) i) / (n : ℝ) < 2 * ε :=
    (div_le_div_of_nonneg_right hsum hnR.le).trans_lt hsmallMean
  have hmean' := (div_lt_iff₀ hnR).mp hmean
  rw [sum_signMean_edgeSign (H n) (hH n)] at hmean'
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hdev := (div_lt_iff₀ hN).mp hmean'
  have hcardNat : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by
    rw [hcardNat, Nat.cast_pow, Nat.cast_ofNat]
  have hsplit : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1 : ℕ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [hcard, hsplit] at hdev
  nlinarith only [hdev]

lemma curvatureVariance_ratio_le_average (s : Fin n → Cube n → ℝ) (hn : 2 ≤ n) :
    curvatureVariance s / (n : ℝ) ^ 2 ≤ averageCurvatureVariance s := by
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hnR
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnpos (sub_pos.mpr hnR)
  unfold averageCurvatureVariance
  apply (div_le_div_iff₀ (pow_pos hnpos 2) hden).2
  have hnonneg : 0 ≤ curvatureVariance s * ((n : ℝ) ^ 2 + (n : ℝ)) :=
    mul_nonneg (curvatureVariance_nonneg s) (by positivity)
  nlinarith only [hnonneg]

theorem curvatureVariance_isLittleO_of_average_tendsto_zero
    (H : (n : ℕ) → SimpleGraph (Cube n))
    (hchi : Tendsto (fun n : ℕ => averageCurvatureVariance (edgeSign (H n)))
      atTop (𝓝 (0 : ℝ))) :
    (fun n : ℕ => curvatureVariance (edgeSign (H n))) =o[atTop]
      (fun n => (n : ℝ) ^ 2) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      curvatureVariance (edgeSign (H n)) / (n : ℝ) ^ 2 ≤
        averageCurvatureVariance (edgeSign (H n)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact curvatureVariance_ratio_le_average (edgeSign (H n)) hn
  have hratio : Tendsto
      (fun n : ℕ => curvatureVariance (edgeSign (H n)) / (n : ℝ) ^ 2)
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hchi
      (Eventually.of_forall fun n => div_nonneg (curvatureVariance_nonneg (edgeSign (H n)))
        (sq_nonneg (n : ℝ))) hbound
  have hnonzero : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 = 0 → curvatureVariance (edgeSign (H n)) = 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    intro hzero
    exact False.elim ((ne_of_gt (pow_pos hnR 2)) hzero)
  exact (Asymptotics.isLittleO_iff_tendsto' hnonzero).2 hratio

theorem eventually_edge_count_lt_half_add_of_averageCurvatureVariance_tendsto_zero
    (H : (n : ℕ) → SimpleGraph (Cube n))
    (hH : ∀ n, H n ≤ SimpleGraph.hypercube n)
    (hfree : ∀ n, ¬ SimpleGraph.cycleGraph 4 ⊑ H n)
    (hchi : Tendsto (fun n : ℕ => averageCurvatureVariance (edgeSign (H n)))
      atTop (𝓝 (0 : ℝ))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((H n).edgeSet.ncard : ℝ) < (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) :=
  eventually_edge_count_lt_half_add_of_curvatureVariance_isLittleO H hH hfree
    (curvatureVariance_isLittleO_of_average_tendsto_zero H hchi) ε hε

end MathFleet.W33.DirectionalCurvature
