
/-!
Exact signed degree energy from actual cube edges. An unordered geometric face
has four possible roots and two orders of its directions. Accordingly its
unrooted geometric defect is the ordered-root defect divided by eight.
-/

namespace MathFleet.W33.SignedFaceDefect

open MathFleet.W33.OddSigning
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

noncomputable def subsetRootDefect (H : SimpleGraph (Cube n)) (I : Finset (Fin n)) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, if i = j then 0 else ∑ v : Cube n, faceDefect H v i j

noncomputable def geometricDefect (H : SimpleGraph (Cube n)) : ℝ :=
  subsetRootDefect H Finset.univ / 8

lemma row_sum_sq_eq_pair_sum (s : Fin n → Cube n → ℝ) (I : Finset (Fin n)) :
    (∑ v : Cube n, (∑ i ∈ I, s i v) ^ 2) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ v : Cube n, s i v * s j v := by
  calc
    _ = ∑ v : Cube n, ∑ i ∈ I, ∑ j ∈ I, s i v * s j v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm

theorem subset_signed_energy_eq_face_defect (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (I : Finset (Fin n)) :
    (∑ v : Cube n, (∑ i ∈ I, edgeSign H i v) ^ 2) =
      (I.card : ℝ) * (Fintype.card (Cube n) : ℝ) + subsetRootDefect H I := by
  have hpair (i j : Fin n) :
      (∑ v : Cube n, edgeSign H i v * edgeSign H j v) =
        (if i = j then (Fintype.card (Cube n) : ℝ) else 0) +
        (if i = j then 0 else ∑ v : Cube n, faceDefect H v i j) := by
    by_cases hij : i = j
    · subst j
      simp only [if_true, add_zero, ← pow_two, edgeSign_sq, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
    · simp only [hij, if_false, zero_add]
      exact sum_edgeSign_product_eq_sum_faceDefect H hfree hij
  rw [row_sum_sq_eq_pair_sum]
  simp only [hpair, Finset.sum_add_distrib, subsetRootDefect]
  congr 1
  calc
    _ = ∑ _i ∈ I, (Fintype.card (Cube n) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [hi]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

theorem subset_signed_sum_sq_le_face_defect (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (I : Finset (Fin n)) :
    (∑ v : Cube n, ∑ i ∈ I, edgeSign H i v) ^ 2 ≤
      (Fintype.card (Cube n) : ℝ) *
        ((I.card : ℝ) * (Fintype.card (Cube n) : ℝ) + subsetRootDefect H I) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Cube n => (1 : ℝ)) (fun v => ∑ i ∈ I, edgeSign H i v)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hcs
  rwa [subset_signed_energy_eq_face_defect H hfree I] at hcs

lemma sum_edgeSign_at_vertex (H : SimpleGraph (Cube n)) (hH : H ≤ SimpleGraph.hypercube n)
    (v : Cube n) :
    (∑ i : Fin n, edgeSign H i v) = 2 * (H.degree v : ℝ) - (n : ℝ) := by
  have hnat : (∑ i : Fin n, if H.Adj v (flipCube v i) then (1 : ℕ) else 0) = H.degree v := by
    rw [OMA.R_Erdos86_erdos_86_R2.degree_eq_card_flip H hH v, Finset.card_filter]
  have hadj : (∑ i : Fin n, if H.Adj v (flipCube v i) then (1 : ℝ) else 0) =
      (H.degree v : ℝ) := by exact_mod_cast hnat
  have hp (i : Fin n) : edgeSign H i v =
      2 * (if H.Adj v (flipCube v i) then (1 : ℝ) else 0) - 1 := by
    unfold edgeSign
    split_ifs <;> norm_num
  simp only [hp, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hadj]

theorem signed_degree_energy_eq_geometric_defect (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ v : Cube n, (2 * (H.degree v : ℝ) - (n : ℝ)) ^ 2) =
      (n : ℝ) * (Fintype.card (Cube n) : ℝ) + 8 * geometricDefect H := by
  have h := subset_signed_energy_eq_face_defect H hfree Finset.univ
  simp only [sum_edgeSign_at_vertex H hH, Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  unfold geometricDefect
  ring

theorem mean_signed_degree_sq_eq_geometric_defect (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ v : Cube n, (2 * (H.degree v : ℝ) - (n : ℝ)) ^ 2) /
        (Fintype.card (Cube n) : ℝ) =
      (n : ℝ) + 8 * geometricDefect H / (Fintype.card (Cube n) : ℝ) := by
  have hN : (Fintype.card (Cube n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Cube n) ≠ 0)
  rw [signed_degree_energy_eq_geometric_defect H hH hfree, add_div,
    mul_div_cancel_right₀ _ hN]

end MathFleet.W33.SignedFaceDefect
