
/-!
Finite near-certificate estimate with an explicit curvature remainder.
This is the within-subcube half-density bound for a direction whose
edges are almost all present. No assumption that a global extremizer
has such a direction or certificate is made.
-/

namespace MathFleet.W33.CertificateDirection

open MathFleet.W33.OddSigning MathFleet.W33.DirectionalCurvature
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

noncomputable def missingFraction (H : SimpleGraph (Cube n)) (i : Fin n) : ℝ :=
  (1 - signMean (edgeSign H) i) / 2

theorem missingFraction_eq_absent_frequency (H : SimpleGraph (Cube n)) (i : Fin n) :
    missingFraction H i =
      (∑ v : Cube n, if ¬ H.Adj v (flipCube v i) then (1 : ℝ) else 0) /
        (Fintype.card (Cube n) : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hp (v : Cube n) :
      2 * (if ¬ H.Adj v (flipCube v i) then (1 : ℝ) else 0) = 1 - edgeSign H i v := by
    by_cases h : H.Adj v (flipCube v i) <;> norm_num [edgeSign, h]
  have hs : 2 * (∑ v : Cube n, if ¬ H.Adj v (flipCube v i) then (1 : ℝ) else 0) =
      (Fintype.card (Cube n) : ℝ) - ∑ v : Cube n, edgeSign H i v := by
    simp only [Finset.mul_sum, hp, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold missingFraction signMean
  apply (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hN.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  linarith only [hs]

theorem sum_signMean_add_incident_even_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (i : Fin n) :
    (∑ j : Fin n, signMean (edgeSign H) j) + (∑ j : Fin n, evenFraction (edgeSign H) i j) ≤
      ((n : ℝ) - 1) - ((n : ℝ) - 2) * signMean (edgeSign H) i := by
  let m : Fin n → ℝ := signMean (edgeSign H)
  let e : Fin n → ℝ := evenFraction (edgeSign H) i
  have hp (j : Fin n) :
      m j + e j ≤ (1 - m i) + (if j = i then 2 * m i - 1 else 0) := by
    by_cases hji : j = i
    · subst j
      simp only [e, evenFraction_self, add_zero, if_true]
      linarith
    · have h := signMean_add_le_odd_fraction H hfree (Ne.symm hji)
      change m i + m j ≤ 1 - e j at h
      simp only [hji, if_false, add_zero]
      linarith
  calc
    _ = ∑ j : Fin n, (m j + e j) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ j : Fin n, ((1 - m i) + (if j = i then 2 * m i - 1 else 0)) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [nsmul_eq_mul, m] <;> ring

theorem edge_count_le_near_certificate_with_remainder (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (i : Fin n) :
    4 * (H.edgeSet.ncard : ℝ) ≤ (Fintype.card (Cube n) : ℝ) *
      ((n : ℝ) + 1 + 2 * ((n : ℝ) - 2) * missingFraction H i -
        ∑ j : Fin n, evenFraction (edgeSign H) i j) := by
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have h := sum_signMean_add_incident_even_le H hfree i
  rw [sum_signMean_edgeSign H hH] at h
  have hd :
      (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) /
          (Fintype.card (Cube n) : ℝ) ≤
        ((n : ℝ) - 1) - ((n : ℝ) - 2) * signMean (edgeSign H) i -
          ∑ j : Fin n, evenFraction (edgeSign H) i j := by linarith only [h]
  have hraw := (div_le_iff₀ hN).mp hd
  unfold missingFraction
  nlinarith only [hraw]

theorem edge_count_le_near_certificate (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (i : Fin n) :
    4 * (H.edgeSet.ncard : ℝ) ≤ (Fintype.card (Cube n) : ℝ) *
      ((n : ℝ) + 1 + 2 * ((n : ℝ) - 2) * missingFraction H i) := by
  have h := edge_count_le_near_certificate_with_remainder H hH hfree i
  have he : 0 ≤ ∑ j : Fin n, evenFraction (edgeSign H) i j :=
    Finset.sum_nonneg fun j _ => evenFraction_nonneg (edgeSign H) i j
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ he) (Nat.cast_nonneg _))

end MathFleet.W33.CertificateDirection
