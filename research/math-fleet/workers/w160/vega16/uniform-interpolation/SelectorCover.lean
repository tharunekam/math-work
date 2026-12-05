import Mathlib

open scoped BigOperators

namespace W160SelectorCover

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [Fintype V]

noncomputable def blend (p : ι → ℝ) (w : ι → V → ℝ) : V → ℝ := ∑ i, p i • w i

theorem blend_apply (p : ι → ℝ) (w : ι → V → ℝ) (z : V) :
    blend p w z = ∑ i, p i * w i z := by
  simp [blend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem blend_mass (p : ι → ℝ) (w : ι → V → ℝ) (m : ℝ)
    (hp : ∑ i, p i = 1) (hw : ∀ i, ∑ z, w i z = m) :
    ∑ z, blend p w z = m := by
  calc
    _ = ∑ z, ∑ i, p i * w i z := by simp only [blend_apply]
    _ = ∑ i, ∑ z, p i * w i z := Finset.sum_comm
    _ = ∑ i, p i * m := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hw i]
    _ = m := by rw [← Finset.sum_mul, hp, one_mul]

theorem bilinear_blend (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (p : ι → ℝ) (s t : ι → V → ℝ) :
    B (blend p s) (blend p t) = ∑ i, ∑ j, p i * p j * B (s i) (t j) := by
  simp [blend, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem interchange (f : κ → ι → ι → ℝ) :
    (∑ k, ∑ i, ∑ j, f k i j) = ∑ i, ∑ j, ∑ k, f k i j := by
  calc
    _ = ∑ i, ∑ k, ∑ j, f k i j := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem some_at_most [Nonempty κ] (q score : κ → ℝ) (U : ℝ)
    (hq : ∀ k, 0 < q k) (hqsum : ∑ k, q k = 1) (h : ∑ k, q k * score k ≤ U) :
    ∃ k, score k ≤ U := by
  by_contra! higher
  have strict : (∑ k, q k * U) < ∑ k, q k * score k := by
    apply Finset.sum_lt_sum
    · intro k _
      exact (mul_lt_mul_of_pos_left (higher k) (hq k)).le
    · obtain ⟨k⟩ := ‹Nonempty κ›
      exact ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (higher k) (hq k)⟩
  rw [← Finset.sum_mul, hqsum, one_mul] at strict
  exact (not_lt_of_ge h) strict

/-- A correlated bank of feasible vertex halves certifies the entire convex hull
when its mean polarized cost is bounded on each ordered pair of vertices. -/
theorem sparse_on_hull [Nonempty κ]
    (B : (V → ℝ) →ₗ[ℝ] (V → ℝ) →ₗ[ℝ] ℝ)
    (p : ι → ℝ) (q : κ → ℝ) (w : ι → V → ℝ) (h : κ → ι → V → ℝ) (U : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (hq : ∀ k, 0 < q k) (hqsum : ∑ k, q k = 1)
    (hbox : ∀ k i z, 0 ≤ h k i z ∧ h k i z ≤ w i z)
    (hmass : ∀ k i, ∑ z, h k i z = 1/2)
    (hc : ∀ i j, ∑ k, q k * (B (h k i) (h k j) +
      B (w i-h k i) (w j-h k j)) ≤ U) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ blend p w z) ∧ (∑ z, s z = 1/2) ∧
      B s s + B (blend p w-s) (blend p w-s) ≤ U := by
  let other : κ → ι → V → ℝ := fun k i => w i-h k i
  let cross : κ → ι → ι → ℝ := fun k i j => B (h k i) (h k j) + B (other k i) (other k j)
  have sub (k : κ) : blend p w-blend p (h k) = blend p (other k) := by
    simp only [blend, other, smul_sub, Finset.sum_sub_distrib]
  let score : κ → ℝ := fun k => B (blend p (h k)) (blend p (h k)) +
    B (blend p (other k)) (blend p (other k))
  have coeff (k : κ) : q k*score k = ∑ i, ∑ j, q k*(p i*p j*cross k i j) := by
    dsimp only [score, cross]
    simp only [bilinear_blend, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  have bound : (∑ k, q k*score k) ≤ U := by
    calc
      _ = ∑ k, ∑ i, ∑ j, q k*(p i*p j*cross k i j) := Finset.sum_congr rfl fun k _ => coeff k
      _ = ∑ i, ∑ j, ∑ k, q k*(p i*p j*cross k i j) := interchange _
      _ = ∑ i, ∑ j, p i*p j*(∑ k, q k*cross k i j) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ ∑ i, ∑ j, p i*p j*U := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hc i j) (mul_nonneg (hp i) (hp j))
      _ = U := by
        have eq : (∑ i, ∑ j, p i*p j*U) = (∑ i, p i)*(∑ j, p j)*U := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [eq, hpsum]
        ring
  obtain ⟨k,hk⟩ := some_at_most q score U hq hqsum bound
  refine ⟨blend p (h k), ?_, blend_mass p (h k) (1/2) hpsum (hmass k), ?_⟩
  · intro z
    simp only [blend_apply]
    exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hbox k i z).1,
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbox k i z).2 (hp i)⟩
  · rw [sub k]
    exact hk

end W160SelectorCover
