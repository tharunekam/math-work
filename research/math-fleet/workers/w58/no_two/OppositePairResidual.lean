import NoTwoDegree

/-! Conditional covariances of the two parallel-pair indicators of a cube square. -/

open SimpleGraph Finset
open scoped BigOperators Classical

namespace MathFleet.W58.OppositePairResidual

variable {K : Type*} [Fintype K] [Nonempty K]

noncomputable def mean (f : K → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card K

private theorem sum_eq_card_mul_mean (f : K → ℝ) :
    (∑ x, f x) = (Fintype.card K : ℝ) * mean f := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ = ((∑ x, f x) / (Fintype.card K : ℝ)) * Fintype.card K := (div_mul_cancel₀ _ hn).symm
    _ = _ := mul_comm _ _

theorem centered_product (f g : K → ℝ) (hd : ∀ x, f x * g x = 0) :
    (∑ x, (f x - mean f) * (g x - mean g)) =
      -(Fintype.card K : ℝ) * mean f * mean g := by
  calc
    _ = ∑ x, (f x * g x - mean g * f x - mean f * g x + mean f * mean g) :=
      Finset.sum_congr rfl fun x _ => by ring
    _ = (∑ x, f x * g x) - mean g * (∑ x, f x) - mean f * (∑ x, g x) +
        (Fintype.card K : ℝ) * (mean f * mean g) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = _ := by
      simp only [hd, Finset.sum_const_zero, sum_eq_card_mul_mean f, sum_eq_card_mul_mean g]
      ring

theorem difference_energy (f g : K → ℝ) (hd : ∀ x, f x * g x = 0) :
    4 * (Fintype.card K : ℝ) * mean f * mean g ≤
      ∑ x, ((f x - mean f) - (g x - mean g)) ^ 2 := by
  have hnon : 0 ≤ ∑ x, ((f x - mean f) + (g x - mean g)) ^ 2 :=
    Finset.sum_nonneg fun x _ => sq_nonneg _
  have hdecomp : (∑ x, ((f x - mean f) - (g x - mean g)) ^ 2) =
      (∑ x, ((f x - mean f) + (g x - mean g)) ^ 2) -
      4 * ∑ x, (f x - mean f) * (g x - mean g) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hdecomp, centered_product f g hd]
  nlinarith only [hnon]

noncomputable def pairFlag {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (v : Fin n → Bool) (i j : Fin n) : ℝ :=
  ((NoTwoDegree.edge H v i * NoTwoDegree.edge H (NoTwoDegree.flip v j) i : ℕ) : ℝ)

theorem pair_disjoint {n : ℕ} (H : SimpleGraph (Fin n → Bool)) (hfree : ¬ cycleGraph 4 ⊑ H)
    (v : Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    pairFlag H v i j * pairFlag H v j i = 0 := by
  have h := NoTwoDegree.face_le_three H hfree v hij
  unfold NoTwoDegree.face at h
  have hz : NoTwoDegree.edge H v i = 0 ∨
      NoTwoDegree.edge H (NoTwoDegree.flip v j) i = 0 ∨
      NoTwoDegree.edge H v j = 0 ∨ NoTwoDegree.edge H (NoTwoDegree.flip v i) j = 0 := by
    omega
  rcases hz with he | he | he | he <;> simp [pairFlag, he]

/-- Sampling an arbitrary finite family of vertices allows the family to be an
entire syndrome fiber, with repeated vertices also permitted. -/
theorem cube_fiber_product {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (sample : K → (Fin n → Bool)) {i j : Fin n} (hij : i ≠ j) :
    let f := fun x => pairFlag H (sample x) i j
    let g := fun x => pairFlag H (sample x) j i
    (∑ x, (f x - mean f) * (g x - mean g)) =
      -(Fintype.card K : ℝ) * mean f * mean g :=
  centered_product _ _ fun x => pair_disjoint H hfree (sample x) hij

theorem cube_fiber_energy {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hfree : ¬ cycleGraph 4 ⊑ H) (sample : K → (Fin n → Bool)) {i j : Fin n} (hij : i ≠ j) :
    let f := fun x => pairFlag H (sample x) i j
    let g := fun x => pairFlag H (sample x) j i
    4 * (Fintype.card K : ℝ) * mean f * mean g ≤
      ∑ x, ((f x - mean f) - (g x - mean g)) ^ 2 :=
  difference_energy _ _ fun x => pair_disjoint H hfree (sample x) hij

#print axioms centered_product
#print axioms difference_energy
#print axioms pair_disjoint
#print axioms cube_fiber_product
#print axioms cube_fiber_energy

end MathFleet.W58.OppositePairResidual
