module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A finite centered second-moment inequality for component contrasts in
C₄-free graphs. Working over the integers avoids square roots and denominators.
-/
public section

namespace Erdos552.ComponentVariance

def applyMatrix {V : Type*} [Fintype V] (a : V → V → ℤ) (x : V → ℤ) (i : V) : ℤ :=
  ∑ j, a i j * x j

private theorem symmetric_pairing {V : Type*} [Fintype V]
    (a : V → V → ℤ) (hs : ∀ i j, a i j = a j i) (z x : V → ℤ) :
    ∑ i, z i * applyMatrix a x i = ∑ j, applyMatrix a z j * x j := by
  unfold applyMatrix
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j]
  ring

/-- Given the centered adjacency norm bound, the variance of A²x is at most
K times the squared norm of Ax. For a component contrast x the graph
codegree identity identifies A²x with (degree - 1 - leaveDegree) times x. -/
theorem centered_second_moment {V : Type*} [Fintype V]
    (a : V → V → ℤ) (hs : ∀ i j, a i j = a j i) (K : ℤ) (hK : 0 ≤ K)
    (hnorm : ∀ z : V → ℤ, (∑ i, z i) = 0 →
      (∑ i, (applyMatrix a z i) ^ 2) ≤ K * ∑ i, (z i) ^ 2)
    (x : V → ℤ) :
    let n : ℤ := Fintype.card V
    let y := applyMatrix a (applyMatrix a x)
    n * (∑ i, (y i) ^ 2) - (∑ i, y i) ^ 2 ≤
      K * n * ∑ i, (applyMatrix a x i) ^ 2 := by
  let n : ℤ := Fintype.card V
  let y := applyMatrix a (applyMatrix a x)
  let s := ∑ i, y i
  let d := n * (∑ i, (y i) ^ 2) - s ^ 2
  let z := fun i => n * y i - s
  let e := ∑ i, (applyMatrix a x i) ^ 2
  change d ≤ K * n * e
  have hz : ∑ i, z i = 0 := by
    simp [z, Finset.sum_sub_distrib, ← Finset.mul_sum, n, s]
  have hd : (∑ i, z i * y i) = d := by
    calc
      _ = ∑ i, (n * (y i) ^ 2 - s * y i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        dsimp only [d, s]
        ring
  have hzn : (∑ i, (z i) ^ 2) = n * d := by
    calc
      _ = ∑ i, (n ^ 2 * (y i) ^ 2 - (2 * n * s) * y i + s ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [z]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [d, n, s]
        ring
  have he : 0 ≤ e := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (applyMatrix a z) (applyMatrix a x)
  rw [← symmetric_pairing a hs z (applyMatrix a x)] at hc
  change (∑ i, z i * y i) ^ 2 ≤ (∑ i, (applyMatrix a z i) ^ 2) * e at hc
  rw [hd] at hc
  have hbound := mul_le_mul_of_nonneg_right (hnorm z hz) he
  rw [hzn] at hbound
  have hlast := hc.trans hbound
  by_cases hpos : 0 < d
  · by_contra! h
    have hstrict := mul_lt_mul_of_pos_right h hpos
    nlinarith only [hlast, hstrict]
  · exact le_trans (le_of_not_gt hpos) (mul_nonneg (mul_nonneg hK (by simp [n])) he)

/-- Matrix composition written as common-neighbor counts. -/
private theorem square_apply {V : Type*} [Fintype V] (a : V → V → ℤ) (z : V → ℤ) (i : V) :
    applyMatrix a (applyMatrix a z) i = ∑ j, (∑ w, a i w * a w j) * z j := by
  unfold applyMatrix
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  ring

private theorem square_centered {V : Type*} [Fintype V] [DecidableEq V]
    (a l : V → V → ℤ) (g z : V → ℤ) (hz : (∑ i, z i) = 0)
    (codegree : ∀ i j, ∑ w, a i w * a w j = 1 - l i j + if i = j then g i - 1 else 0)
    (i : V) :
    applyMatrix a (applyMatrix a z) i = (g i - 1) * z i - ∑ j, l i j * z j := by
  rw [square_apply]
  calc
    _ = ∑ j, (z j - l i j * z j + if i = j then (g i - 1) * z j else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [codegree]
      by_cases h : i = j
      · simp only [if_pos h]
        ring
      · simp only [if_neg h, add_zero]
        ring
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hz]
      ring

/-- The integer Dirichlet energy of a symmetric nonnegative leave matrix. -/
private theorem leave_energy {V : Type*} [Fintype V] (l : V → V → ℤ)
    (ls : ∀ i j, l i j = l j i) (z : V → ℤ) :
    (∑ i, ∑ j, l i j * (z i + z j) ^ 2) =
      2 * (∑ i, (∑ j, l i j) * (z i) ^ 2) + 2 * (∑ i, ∑ j, l i j * z i * z j) := by
  have swap : (∑ i, ∑ j, l i j * (z j) ^ 2) = ∑ i, (∑ j, l i j) * (z i) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [ls i j]
  calc
    _ = ∑ i, ∑ j, (l i j * (z i) ^ 2 + l i j * (z j) ^ 2 + 2 * (l i j * z i * z j)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [swap]
      ring

/-- Derive the centered norm bound used in the second-moment theorem directly
from the graph's pointwise codegrees and leave degrees. -/
theorem centered_norm_of_codegrees {V : Type*} [Fintype V] [DecidableEq V]
    (a l : V → V → ℤ) (g : V → ℤ) (K : ℤ)
    (asymm : ∀ i j, a i j = a j i) (lsymm : ∀ i j, l i j = l j i)
    (lpos : ∀ i j, 0 ≤ l i j)
    (codegree : ∀ i j, ∑ w, a i w * a w j = 1 - l i j + if i = j then g i - 1 else 0)
    (bound : ∀ i, g i - 1 + (∑ j, l i j) ≤ K) (z : V → ℤ) (hz : (∑ i, z i) = 0) :
    (∑ i, (applyMatrix a z i) ^ 2) ≤ K * ∑ i, (z i) ^ 2 := by
  have hdir : 0 ≤ ∑ i, ∑ j, l i j * (z i + z j) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (lpos i j) (sq_nonneg _)
  rw [leave_energy l lsymm z] at hdir
  have hmain : (∑ i, (applyMatrix a z i) ^ 2) =
      (∑ i, (g i - 1) * (z i) ^ 2) - (∑ i, ∑ j, l i j * z i * z j) := by
    calc
      _ = ∑ i, z i * applyMatrix a (applyMatrix a z) i := by
        simpa only [pow_two] using (symmetric_pairing a asymm z (applyMatrix a z)).symm
      _ = _ := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [square_centered a l g z hz codegree, mul_sub, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl
          intro j _
          ring
  have hsum : (∑ i, (g i - 1) * (z i) ^ 2) + (∑ i, (∑ j, l i j) * (z i) ^ 2)
      ≤ K * ∑ i, (z i) ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (bound i) (sq_nonneg _)
  omega

/-- For any centered integral contrast that is constant along leave edges,
the variance of the degree surplus times the contrast is bounded by its
explicit two-walk energy. No spectral hypothesis is needed beyond the
pointwise graph counts and degree bounds. -/
theorem component_variance {V : Type*} [Fintype V] [DecidableEq V]
    (a l : V → V → ℤ) (g : V → ℤ) (K : ℤ) (hK : 0 ≤ K)
    (asymm : ∀ i j, a i j = a j i) (lsymm : ∀ i j, l i j = l j i)
    (lpos : ∀ i j, 0 ≤ l i j)
    (codegree : ∀ i j, ∑ w, a i w * a w j = 1 - l i j + if i = j then g i - 1 else 0)
    (bound : ∀ i, g i - 1 + (∑ j, l i j) ≤ K)
    (x : V → ℤ) (hx : (∑ i, x i) = 0)
    (closed : ∀ i j, l i j ≠ 0 → x i = x j) :
    let n : ℤ := Fintype.card V
    let u := fun i => g i - 1 - ∑ j, l i j
    n * (∑ i, (u i * x i) ^ 2) - (∑ i, u i * x i) ^ 2 ≤
      K * n * ∑ i, u i * (x i) ^ 2 := by
  let u := fun i => g i - 1 - ∑ j, l i j
  have hy (i : V) : applyMatrix a (applyMatrix a x) i = u i * x i := by
    have hc : (∑ j, l i j * x j) = (∑ j, l i j) * x i := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : l i j = 0
      · simp [h]
      · rw [closed i j h]
    rw [square_centered a l g x hx codegree, hc]
    dsimp only [u]
    ring
  have he : (∑ i, (applyMatrix a x i) ^ 2) = ∑ i, u i * (x i) ^ 2 := by
    calc
      _ = ∑ i, x i * applyMatrix a (applyMatrix a x) i := by
        simpa only [pow_two] using (symmetric_pairing a asymm x (applyMatrix a x)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hy]
        ring
  have hs := centered_second_moment a asymm K hK
    (centered_norm_of_codegrees a l g K asymm lsymm lpos codegree bound) x
  dsimp only at hs ⊢
  simp only [hy, he] at hs
  exact hs

end Erdos552.ComponentVariance

#print axioms Erdos552.ComponentVariance.centered_second_moment

#print axioms Erdos552.ComponentVariance.centered_norm_of_codegrees

#print axioms Erdos552.ComponentVariance.component_variance
