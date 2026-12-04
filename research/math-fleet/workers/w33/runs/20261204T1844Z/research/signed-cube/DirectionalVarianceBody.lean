
/-!
# An unconditional finite curvature-variance constraint

This continuation retains the measured variance of the face sign product.
It does not assert that the variance tends to zero for unrestricted
square-free graph families. All powers in the cubic constraint are natural
powers; the proof uses two finite Cauchy inequalities and real square roots.
-/

namespace MathFleet.W33.DirectionalCurvature

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

noncomputable def positiveMean (s : Fin n → Cube n → ℝ) (i : Fin n) : ℝ :=
  max (signMean s i) 0

noncomputable def curvatureVariance (s : Fin n → Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then evenFraction s i j * (1 - evenFraction s i j) else 0

lemma positiveMean_nonneg (s : Fin n → Cube n → ℝ) (i : Fin n) :
    0 ≤ positiveMean s i := le_max_right _ _

lemma curvatureVariance_nonneg (s : Fin n → Cube n → ℝ) :
    0 ≤ curvatureVariance s := by
  unfold curvatureVariance
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (evenFraction_nonneg s i j)
      (sub_nonneg.mpr (evenFraction_le_one s i j))
  · exact le_rfl

lemma sum_sq_cube_le_card_mul_sum_cube_sq (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin n, (x i) ^ 2) ^ 3 ≤
      (n : ℝ) * (∑ i : Fin n, (x i) ^ 3) ^ 2 := by
  let A : ℝ := ∑ i : Fin n, (x i) ^ 2
  let B : ℝ := ∑ i : Fin n, (x i) ^ 3
  let C : ℝ := ∑ i : Fin n, x i
  have hsqrt (i : Fin n) : (Real.sqrt (x i)) ^ 2 = x i := Real.sq_sqrt (hx i)
  have hleft :
      (∑ i : Fin n, (x i * Real.sqrt (x i)) * Real.sqrt (x i)) = A := by
    apply Finset.sum_congr rfl
    intro i _
    change (x i * Real.sqrt (x i)) * Real.sqrt (x i) = (x i) ^ 2
    calc
      _ = x i * (Real.sqrt (x i)) ^ 2 := by ring
      _ = (x i) ^ 2 := by rw [hsqrt]; ring
  have hfirst : (∑ i : Fin n, (x i * Real.sqrt (x i)) ^ 2) = B := by
    apply Finset.sum_congr rfl
    intro i _
    change (x i * Real.sqrt (x i)) ^ 2 = (x i) ^ 3
    rw [mul_pow, hsqrt]
    ring
  have hsecond : (∑ i : Fin n, (Real.sqrt (x i)) ^ 2) = C := by
    apply Finset.sum_congr rfl
    intro i _
    exact hsqrt i
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => x i * Real.sqrt (x i)) (fun i => Real.sqrt (x i))
  rw [hleft, hfirst, hsecond] at hcs1
  have hcs2 : C ^ 2 ≤ A * (n : ℝ) := by
    simpa only [C, A, mul_one, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ => (1 : ℝ))
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hBC : 0 ≤ B * C := (sq_nonneg A).trans hcs1
  have hcs1sq : (A ^ 2) ^ 2 ≤ (B * C) ^ 2 :=
    (sq_le_sq₀ (sq_nonneg A) hBC).mpr hcs1
  have hcs2scaled := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg B)
  have hprod : A * A ^ 3 ≤ A * ((n : ℝ) * B ^ 2) := by
    nlinarith only [hcs1sq, hcs2scaled]
  change A ^ 3 ≤ (n : ℝ) * B ^ 2
  by_cases hA0 : A = 0
  · simp only [hA0, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg B)
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    exact le_of_mul_le_mul_left hprod hApos

lemma root_positiveMean_mul_mean (s : Fin n → Cube n → ℝ) (i : Fin n) :
    Real.sqrt (positiveMean s i) * signMean s i =
      (Real.sqrt (positiveMean s i)) ^ 3 := by
  by_cases hm : 0 ≤ signMean s i
  · simp only [positiveMean, max_eq_left hm]
    calc
      Real.sqrt (signMean s i) * signMean s i =
          Real.sqrt (signMean s i) * (Real.sqrt (signMean s i)) ^ 2 := by
        rw [Real.sq_sqrt hm]
      _ = _ := by ring
  · have hm' : signMean s i ≤ 0 := (lt_of_not_ge hm).le
    simp [positiveMean, max_eq_right hm']

lemma root_positiveMean_pair_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    2 * Real.sqrt (positiveMean (edgeSign H) i) *
        Real.sqrt (positiveMean (edgeSign H) j) * evenFraction (edgeSign H) i j ≤
      evenFraction (edgeSign H) i j * (1 - evenFraction (edgeSign H) i j) := by
  have he0 := evenFraction_nonneg (edgeSign H) i j
  have he1 := evenFraction_le_one (edgeSign H) i j
  by_cases hi : 0 < signMean (edgeSign H) i
  · by_cases hj : 0 < signMean (edgeSign H) j
    · have hsi : (Real.sqrt (positiveMean (edgeSign H) i)) ^ 2 =
          signMean (edgeSign H) i := by
        simp only [positiveMean, max_eq_left hi.le, Real.sq_sqrt hi.le]
      have hsj : (Real.sqrt (positiveMean (edgeSign H) j)) ^ 2 =
          signMean (edgeSign H) j := by
        simp only [positiveMean, max_eq_left hj.le, Real.sq_sqrt hj.le]
      have hamgm :
          2 * Real.sqrt (positiveMean (edgeSign H) i) *
              Real.sqrt (positiveMean (edgeSign H) j) ≤
            signMean (edgeSign H) i + signMean (edgeSign H) j := by
        nlinarith [sq_nonneg (Real.sqrt (positiveMean (edgeSign H) i) -
          Real.sqrt (positiveMean (edgeSign H) j))]
      have hpair := hamgm.trans (signMean_add_le_odd_fraction H hfree hij)
      have hmul := mul_le_mul_of_nonneg_right hpair he0
      nlinarith only [hmul]
    · have hj' : signMean (edgeSign H) j ≤ 0 := le_of_not_gt hj
      simp only [positiveMean, max_eq_right hj', Real.sqrt_zero, mul_zero,
        zero_mul]
      exact mul_nonneg he0 (sub_nonneg.mpr he1)
  · have hi' : signMean (edgeSign H) i ≤ 0 := le_of_not_gt hi
    simp only [positiveMean, max_eq_right hi', Real.sqrt_zero, mul_zero,
      zero_mul]
    exact mul_nonneg he0 (sub_nonneg.mpr he1)

theorem sum_root_positiveMean_cube_sq_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ i : Fin n, (Real.sqrt (positiveMean (edgeSign H) i)) ^ 3) ^ 2 ≤
      (∑ i : Fin n, positiveMean (edgeSign H) i) + curvatureVariance (edgeSign H) := by
  let a : Fin n → ℝ := fun i => Real.sqrt (positiveMean (edgeSign H) i)
  have ha : ∀ i, 0 ≤ a i := fun i => Real.sqrt_nonneg _
  have hmean :
      (∑ i : Fin n, a i * signMean (edgeSign H) i) =
        ∑ i : Fin n, (Real.sqrt (positiveMean (edgeSign H) i)) ^ 3 := by
    apply Finset.sum_congr rfl
    intro i _
    exact root_positiveMean_mul_mean (edgeSign H) i
  have hdiag : (∑ i : Fin n, (a i) ^ 2) =
      ∑ i : Fin n, positiveMean (edgeSign H) i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (positiveMean_nonneg (edgeSign H) i)
  have hpair :
      2 * (∑ i : Fin n, ∑ j : Fin n,
        if i < j then a i * a j * evenFraction (edgeSign H) i j else 0) ≤
        curvatureVariance (edgeSign H) := by
    unfold curvatureVariance
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i < j
    · simp only [hij, if_true]
      have h := root_positiveMean_pair_le H hfree (ne_of_lt hij)
      simpa only [a, mul_assoc] using h
    · simp [hij]
  have h := weighted_sign_mean_sq_le (edgeSign H) (edgeSign_symm H) (edgeSign_sq H) a ha
  rw [hmean, hdiag] at h
  linarith

theorem positiveMean_sum_cube_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ i : Fin n, positiveMean (edgeSign H) i) ^ 3 ≤
      (n : ℝ) * ((∑ i : Fin n, positiveMean (edgeSign H) i) +
        curvatureVariance (edgeSign H)) := by
  have hpower := sum_sq_cube_le_card_mul_sum_cube_sq
    (fun i => Real.sqrt (positiveMean (edgeSign H) i)) (fun _ => Real.sqrt_nonneg _)
  have hsq :
      (∑ i : Fin n, (Real.sqrt (positiveMean (edgeSign H) i)) ^ 2) =
        ∑ i : Fin n, positiveMean (edgeSign H) i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (positiveMean_nonneg (edgeSign H) i)
  rw [hsq] at hpower
  exact hpower.trans (mul_le_mul_of_nonneg_left
    (sum_root_positiveMean_cube_sq_le H hfree) (Nat.cast_nonneg n))

end MathFleet.W33.DirectionalCurvature
