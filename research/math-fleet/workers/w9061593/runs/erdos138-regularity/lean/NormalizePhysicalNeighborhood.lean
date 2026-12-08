import Mathlib

open scoped BigOperators
open Finset

namespace E138Regularity.PhysicalProbeSampling

/-- Normalize the true left and right subweights. Each retains at least a
δ-fraction of the physical mass p. The kernel and all of its entries are
unchanged when passing to the resulting probability measures. -/
theorem normalize_original_neighborhood {I X : Type*} [Fintype I] [Fintype X]
    {p δ : ℝ} (pp : 0 < p) (dp : 0 < δ) (L : I → ℝ) (V : X → ℝ) (R : I → X → ℝ)
    (nl : ∀ i, 0 ≤ L i) (nv : ∀ x, 0 ≤ V x) (cap : ∀ i x, R i x ≤ 1)
    (lm : (∑ i, L i) ≤ p) (vm : (∑ x, V x) ≤ p)
    (visible : δ*p^2 ≤ ∑ i : I, ∑ x : X, L i*V x*R i x) :
    let l := ∑ i, L i
    let v := ∑ x, V x
    δ*p ≤ l ∧ δ*p ≤ v ∧ (∑ i, L i/l)=1 ∧ (∑ x, V x/v)=1 ∧
      δ ≤ ∑ x, (V x/v)*∑ i, (L i/l)*R i x := by
  classical
  intro l v
  let W := ∑ i : I, ∑ x : X, L i*V x*R i x
  have l0 : 0 ≤ l := sum_nonneg (fun i _ => nl i)
  have v0 : 0 ≤ v := sum_nonneg (fun x _ => nv x)
  have ub : W ≤ l*v := by
    calc
      _ ≤ ∑ i : I, ∑ x : X, L i*V x := by
        apply sum_le_sum
        intro i _
        apply sum_le_sum
        intro x _
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left (cap i x) (mul_nonneg (nl i) (nv x)))
      _ = _ := by simp_rw [←mul_sum]; rw [←sum_mul]
  have llen : δ*p ≤ l := by
    apply (mul_le_mul_iff_right₀ pp).mp
    calc
      _ = δ*p^2 := by ring
      _ ≤ W := visible
      _ ≤ l*v := ub
      _ ≤ l*p := mul_le_mul_of_nonneg_left vm l0
      _ = p*l := mul_comm _ _
  have vlen : δ*p ≤ v := by
    apply (mul_le_mul_iff_right₀ pp).mp
    calc
      _ = δ*p^2 := by ring
      _ ≤ W := visible
      _ ≤ l*v := ub
      _ ≤ p*v := mul_le_mul_of_nonneg_right lm v0
  have lp : 0 < l := (mul_pos dp pp).trans_le llen
  have vp : 0 < v := (mul_pos dp pp).trans_le vlen
  refine ⟨llen,vlen,?_,?_,?_⟩
  · rw [←sum_div]
    exact div_self lp.ne'
  · rw [←sum_div]
    exact div_self vp.ne'
  · have identity : (∑ x, (V x/v)*∑ i, (L i/l)*R i x)=W/(l*v) := by
      dsimp only [W]
      rw [sum_comm (f := fun (i : I) (x : X) => L i*V x*R i x)]
      simp only [mul_sum,sum_div]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro i _
      ring
    rw [identity]
    apply (le_div_iff₀ (mul_pos lp vp)).mpr
    apply le_trans _ visible
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul lm vm v0 pp.le) dp.le

end E138Regularity.PhysicalProbeSampling
