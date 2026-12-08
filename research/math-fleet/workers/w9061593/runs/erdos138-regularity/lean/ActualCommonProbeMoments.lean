import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Weight of one literal ordered tuple of independent left witnesses. -/
noncomputable def tupleWeight {I : Type*} (P : I → ℝ) {t : ℕ} (s : Fin t → I) : ℝ :=
  ∏ j, P (s j)

noncomputable def tupleHit {I X : Type*} (R : I → X → ℝ) {t : ℕ}
    (s : Fin t → I) (x : X) : ℝ := ∏ j, R (s j) x

theorem exact_tuple_moment {I : Type*} [Fintype I] (P f : I → ℝ) (t : ℕ) :
    (∑ s : Fin t → I, tupleWeight P s * (∏ j, f (s j))) = (∑ i : I, P i*f i)^t := by
  classical
  simp only [tupleWeight,←prod_mul_distrib]
  simpa using (Fintype.prod_sum (fun (_ : Fin t) (i : I) => P i*f i)).symm

private theorem swap_weighted_sums {I X : Type*} [Fintype I] [Fintype X]
    (P : I → ℝ) (V : X → ℝ) (f : I → X → ℝ) :
    (∑ i : I, P i * ∑ x : X, V x * f i x) = ∑ x : X, V x * ∑ i : I, P i * f i x := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro i _
  ring

/-- The first moment for the very same list that tests all right vertices. -/
theorem common_tuple_first_moment {I X : Type*} [Fintype I] [Fintype X]
    (P : I → ℝ) (V : X → ℝ) (R : I → X → ℝ) (t : ℕ) {δ : ℝ}
    (np : ∀ i, 0 ≤ P i) (nv : ∀ x, 0 ≤ V x) (nr : ∀ i x, 0 ≤ R i x)
    (v1 : (∑ x, V x)=1) (dp : 0 ≤ δ)
    (density : δ ≤ ∑ x, V x*∑ i, P i*R i x) :
    δ^t ≤ ∑ s : Fin t → I, tupleWeight P s * ∑ x, V x*tupleHit R s x := by
  rw [swap_weighted_sums]
  calc
    _ ≤ (∑ x, V x*∑ i, P i*R i x)^t := pow_le_pow_left₀ dp density _
    _ ≤ ∑ x, V x*(∑ i, P i*R i x)^t :=
      Real.pow_arith_mean_le_arith_mean_pow univ V (fun x => ∑ i, P i*R i x)
        (fun x _ => nv x) v1 (fun x _ => sum_nonneg (fun i _ => mul_nonneg (np i) (nr i x))) _
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [← exact_tuple_moment P (fun i => R i x) t]
      rfl

/-- The two ends of a poor pair are tested against the same sampled left
tuple. Input probabilities may vanish on an arbitrary set of vertices. -/
theorem common_tuple_bad_pair_moment {I X : Type*} [Fintype I] [Fintype X]
    (P : I → ℝ) (V : X → ℝ) (R : I → X → ℝ) (t : ℕ) {θ : ℝ}
    (np : ∀ i, 0 ≤ P i) (nv : ∀ x, 0 ≤ V x) (nr : ∀ i x, 0 ≤ R i x)
    (v1 : (∑ x, V x)=1) (tp : 0 ≤ θ) :
    let bad (q : X × X) := (∑ i, P i*(R i q.1*R i q.2)) < θ
    let W (q : X × X) := if bad q then V q.1*V q.2 else 0
    (∑ s : Fin t → I, tupleWeight P s *
        ∑ q : X × X, W q*(tupleHit R s q.1*tupleHit R s q.2)) ≤ θ^t := by
  classical
  intro bad W
  have pair (q : X × X) : (∑ s : Fin t → I, tupleWeight P s*(tupleHit R s q.1*tupleHit R s q.2)) =
      (∑ i, P i*(R i q.1*R i q.2))^t := by
    simp only [tupleHit,←prod_mul_distrib]
    exact exact_tuple_moment P (fun i => R i q.1*R i q.2) t
  rw [swap_weighted_sums]
  simp_rw [pair]
  have mass : (∑ q : X × X, V q.1*V q.2)=1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [←mul_sum,v1,mul_one]
    exact v1
  calc
    _ ≤ ∑ q : X × X, (V q.1*V q.2)*θ^t := by
      apply sum_le_sum
      intro q _
      by_cases hq : bad q
      · rw [show W q=V q.1*V q.2 by simp [W,hq]]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg (fun i _ => mul_nonneg (np i) (mul_nonneg (nr i _) (nr i _)))) hq.le t)
          (mul_nonneg (nv _) (nv _))
      · rw [show W q=0 by simp [W,hq],zero_mul]
        exact mul_nonneg (mul_nonneg (nv _) (nv _)) (pow_nonneg tp _)
    _ = _ := by rw [←sum_mul,mass,one_mul]

end E138Regularity.PhysicalProbeSampling
