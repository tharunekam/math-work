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

end Erdos552.ComponentVariance

#print axioms Erdos552.ComponentVariance.centered_second_moment
