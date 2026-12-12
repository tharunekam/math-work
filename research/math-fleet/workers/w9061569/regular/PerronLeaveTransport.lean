import Mathlib

open scoped BigOperators

namespace Erdos552

theorem perron_leave_weighted_transport
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (L : ι → ι → ℝ) (R : κ → κ → ℝ)
    (x : ι → ℝ) (y : κ → ℝ) (g : ι → ℝ) (h : κ → ℝ)
    (r s : ℝ)
    (hL : ∀ k, ∑ i, x i * L i k = r * x k)
    (hR : ∀ k, ∑ j, R k j * y j = s * y k)
    (hc : ∀ i j, (∑ k, A i k * R k j) - (∑ k, L i k * A k j)
      = (g i - h j) * (1 - A i j)) :
    (s-r) * (∑ i, ∑ j, x i * A i j * y j)
      = ∑ i, ∑ j, x i * ((g i - h j) * (1 - A i j)) * y j := by
  classical
  let mass : ℝ := ∑ i, ∑ j, x i * A i j * y j
  have hl : (∑ i, ∑ j, x i * (∑ k, L i k * A k j) * y j) = r * mass := by
    calc
      (∑ i, ∑ j, x i * (∑ k, L i k * A k j) * y j) =
          ∑ i, ∑ j, ∑ k, x i * L i k * A k j * y j := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∑ k, ∑ j, x i * L i k * A k j * y j := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, x i * L i k * A k j * y j := Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, x i * L i k * A k j * y j := by
        apply Finset.sum_congr rfl
        intro k hk
        exact Finset.sum_comm
      _ = ∑ k, ∑ j, r * x k * A k j * y j := by
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul, ← Finset.sum_mul, hL]
      _ = r * mass := by simp only [mass, Finset.mul_sum, mul_assoc]
  have hr : (∑ i, ∑ j, x i * (∑ k, A i k * R k j) * y j) = s * mass := by
    calc
      (∑ i, ∑ j, x i * (∑ k, A i k * R k j) * y j) =
          ∑ i, ∑ j, ∑ k, x i * A i k * (R k j * y j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = ∑ i, ∑ k, ∑ j, x i * A i k * (R k j * y j) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact Finset.sum_comm
      _ = ∑ i, ∑ k, x i * A i k * (s * y k) := by
        simp only [← Finset.mul_sum, hR]
      _ = s * mass := by
        simp only [mass, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro k hk
        ring
  calc
    (s-r) * mass = s * mass - r * mass := by ring
    _ = (∑ i, ∑ j, x i * (∑ k, A i k * R k j) * y j) -
        (∑ i, ∑ j, x i * (∑ k, L i k * A k j) * y j) := by rw [hl, hr]
    _ = ∑ i, ∑ j, x i * ((g i - h j) * (1 - A i j)) * y j := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← sub_mul, ← mul_sub, hc]

theorem perron_leave_positive_mass_zero
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → κ → ℝ) (x : ι → ℝ) (y : κ → ℝ)
    (r s : ℝ) (hne : r ≠ s)
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hA : ∀ i j, 0 ≤ A i j)
    (heq : (s-r) * (∑ i, ∑ j, x i * A i j * y j) = 0) :
    ∀ i j, A i j = 0 := by
  classical
  have hm := (mul_eq_zero.mp heq).resolve_left (sub_ne_zero.mpr hne.symm)
  intro i j
  have hrow : (∑ k, x i * A i k * y k) ≤ ∑ t, ∑ k, x t * A t k * y k :=
    Finset.single_le_sum
      (fun t _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hx t).le (hA t k)) (hy k).le)
      (Finset.mem_univ i)
  have hent : x i * A i j * y j ≤ ∑ k, x i * A i k * y k :=
    Finset.single_le_sum (fun k _ => mul_nonneg (mul_nonneg (hx i).le (hA i k)) (hy k).le)
      (Finset.mem_univ j)
  by_contra hn
  have hp : 0 < x i * A i j * y j := mul_pos (mul_pos (hx i) (lt_of_le_of_ne (hA i j) (Ne.symm hn))) (hy j)
  linarith

theorem perron_leave_ordering
    (r s mass rhs : ℝ) (hm : 0 ≤ mass) (hr : 0 < rhs)
    (heq : (s-r) * mass = rhs) : r < s := by
  by_contra! hn
  have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hm
  linarith

theorem perron_leave_near_square
    (d D M e b a : ℝ)
    (hd : 32 ≤ d) (hD : 0 ≤ D) (hD' : 32*D ≤ 33*d)
    (he : 0 ≤ e) (he' : 32*e ≤ d*d)
    (hM : 16*M ≥ 15*d*d)
    (hb : M*b ≤ e*D*(D-1))
    (ha : 0 ≤ a) (hcap : M-b ≤ (D-1)*a) :
    2*e ≥ b ∧ 5*d ≤ 6*a ∧ 2*d*d ≤ 3*a*(a-1) := by
  have hDs := mul_le_mul hD' hD' (show 0 ≤ 32*D by linarith) (show 0 ≤ 33*d by linarith)
  have hdd : 0 < d*d := mul_pos (by linarith) (by linarith)
  have hDcap : D*(D-1) ≤ 2*M := by nlinarith
  have hMe : 0 < M := by linarith
  have hh := mul_le_mul_of_nonneg_left hDcap he
  have hbe : b ≤ 2*e := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) hMe
    nlinarith
  have hm : 8*(M-b) ≥ 7*d*d := by linarith
  have hmul := mul_le_mul_of_nonneg_right hD' ha
  have haa : 5*d ≤ 6*a := by
    by_contra! hn
    have hp := mul_pos (show 0 < 5*d-6*a by linarith) (show 0 < d by linarith)
    nlinarith
  have h2 : 4*d ≤ 5*(a-1) := by linarith
  have hprod := mul_le_mul haa h2 (show 0 ≤ 4*d by linarith) (show 0 ≤ 6*a by linarith)
  refine ⟨hbe, haa, ?_⟩
  nlinarith

theorem perron_leave_subquadratic_exclusion
    (d b e : ℝ) (hd : 32 ≤ d) (hb : d-1 ≤ 2*b)
    (hp : 2*b*d*d ≤ 3*e*e) (he : 4*e*e ≤ d*d*d) : False := by
  have h1 := mul_le_mul_of_nonneg_right hb (show 0 ≤ d*d by positivity)
  have h2 := mul_nonneg (show 0 ≤ d-4 by linarith) (show 0 ≤ d*d by positivity)
  nlinarith

end Erdos552

#print axioms Erdos552.perron_leave_weighted_transport
#print axioms Erdos552.perron_leave_positive_mass_zero
#print axioms Erdos552.perron_leave_ordering
#print axioms Erdos552.perron_leave_near_square
#print axioms Erdos552.perron_leave_subquadratic_exclusion
