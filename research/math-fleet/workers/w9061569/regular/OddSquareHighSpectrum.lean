import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Exact high-row sum identity from the saturated adjacency and leave blocks. -/
theorem odd_high_sum_equation {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (T : ι → ι → ℝ) (X : ι → κ → ℝ) (Y : ι → μ → ℝ)
    (R : μ → κ → ℝ) (u : ι → ℝ) (lambda : ℝ)
    (hTX : ∀ i, (∑ j, T i j) = ∑ c, X i c)
    (hYR : ∀ i b, Y i b + (∑ c, X i c * R b c) = 1)
    (hR : ∀ c, (∑ b, R b c) = 2)
    (hsym : ∀ i j, T i j = T j i)
    (heig : ∀ i, (∑ j, T i j * u j) = lambda * u i) :
    (∑ b, ∑ i, Y i b * u i) =
      ((Fintype.card μ : ℝ) - 2*lambda) * (∑ i, u i) := by
  classical
  have hx : (∑ i, (∑ c, X i c)*u i) = lambda*(∑ i, u i) := by
    calc
      _ = ∑ i, (∑ j, T i j)*u i := by simp_rw [← hTX]
      _ = ∑ i, ∑ j, T i j*u i := by simp_rw [Finset.sum_mul]
      _ = ∑ j, ∑ i, T j i*u i := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        apply Finset.sum_congr rfl
        intro i hi
        rw [hsym i j]
      _ = ∑ j, lambda*u j := by simp_rw [heig]
      _ = _ := by rw [Finset.mul_sum]
  have haux (i : ι) : (∑ b, ∑ c, X i c*R b c) = 2*(∑ c, X i c) := by
    calc
      _ = ∑ c, ∑ b, X i c*R b c := Finset.sum_comm
      _ = ∑ c, X i c*(∑ b, R b c) := by simp_rw [Finset.mul_sum]
      _ = ∑ c, 2*X i c := by simp_rw [hR, mul_comm]
      _ = _ := by rw [Finset.mul_sum]
  have hy (i : ι) : (∑ b, Y i b) =
      (Fintype.card μ : ℝ) - 2*(∑ c, X i c) := by
    have h : (∑ b, Y i b) + (∑ b, ∑ c, X i c*R b c) =
        (Fintype.card μ : ℝ) := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hYR]
      simp
    rw [haux i] at h
    linarith
  calc
    _ = ∑ i, (∑ b, Y i b)*u i := by rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
    _ = ∑ i, ((Fintype.card μ : ℝ)*u i - 2*((∑ c, X i c)*u i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hy]
      ring
    _ = (Fintype.card μ : ℝ)*(∑ i, u i) -
        2*(∑ i, (∑ c, X i c)*u i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = _ := by rw [hx]; ring

/-- An eigenvector with nonzero sum and squared eigenvalue at least D
    must obey the narrow interval from the Y block. -/
theorem odd_high_eigen_interval (D m lambda sigma norm x y : ℝ)
    (hm : 0 ≤ m) (hD : D ≤ lambda^2) (hn : 0 ≤ norm)
    (hx : 0 ≤ x) (hs : sigma ≠ 0)
    (hgram : x+y=(D-lambda^2)*norm+sigma^2)
    (hcs : (m-2*lambda)^2*sigma^2 ≤ m*y) :
    (m-2*lambda)^2 ≤ m := by
  have hy : y ≤ sigma^2 := by
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hD) hn
    linarith only [h,hgram,hx]
  have h := le_trans hcs (mul_le_mul_of_nonneg_left hy hm)
  by_contra! hnle
  have hpos : 0 < sigma^2 := sq_pos_of_ne_zero hs
  have hh := mul_lt_mul_of_pos_right hnle hpos
  exact (not_lt_of_ge h) hh

/-- At the negative square-D spectral boundary, every eigenvector is
    centered and both rectangular projections vanish. -/
theorem odd_high_negative_centered (D m lambda sigma norm x y : ℝ)
    (hm : 1 < m) (hl : lambda ≤ 0) (hD : D ≤ lambda^2)
    (hn : 0 < norm) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hgram : x+y=(D-lambda^2)*norm+sigma^2)
    (hcs : (m-2*lambda)^2*sigma^2 ≤ m*y) :
    sigma=0 ∧ lambda^2=D ∧ x=0 ∧ y=0 := by
  have hs : sigma=0 := by
    by_contra hnz
    have hi := odd_high_eigen_interval D m lambda sigma norm x y
      (by linarith) hD (le_of_lt hn) hx hnz hgram hcs
    have h1 : m^2 ≤ (m-2*lambda)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ -2*lambda by linarith)
        (show 0 ≤ 2*m-2*lambda by linarith)]
    have h2 : m < m^2 := by
      nlinarith only [mul_pos (show 0 < m by linarith)
        (show 0 < m-1 by linarith)]
    linarith
  have h0 : (D-lambda^2)*norm ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hD) (le_of_lt hn)
  rw [hs] at hgram
  have hxy : x=0 ∧ y=0 := by constructor <;> nlinarith only [hgram,h0,hx,hy]
  have he : lambda^2=D := by
    have hzero : (D-lambda^2)*norm=0 := by
      rw [hxy.1,hxy.2] at hgram
      linarith only [hgram]
    rcases mul_eq_zero.mp hzero with h|h
    · linarith
    · exact False.elim ((ne_of_gt hn) h)
  exact ⟨hs,he,hxy.1,hxy.2⟩

end Erdos552

#print axioms Erdos552.odd_high_sum_equation
#print axioms Erdos552.odd_high_eigen_interval
#print axioms Erdos552.odd_high_negative_centered
