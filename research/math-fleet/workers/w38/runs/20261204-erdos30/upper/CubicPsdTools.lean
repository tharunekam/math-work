import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace W38.CubicPsd

variable {ι : Type*} [Fintype ι]

def squareEnergy (v : ι → ℝ) : ℝ := ∑ i, (v i) ^ 2

def quadratic (M : ι → ι → ℝ) (v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, v i * M i j * v j

theorem squareEnergy_nonneg (v : ι → ℝ) : 0 ≤ squareEnergy v := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)

theorem abs_mul_le_mean_square (a b : ℝ) :
    |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem abs_quadratic_le_of_abs_row_sum
    (R : ι → ι → ℝ) (δ : ℝ)
    (hsymm : ∀ i j, R i j = R j i)
    (hrow : ∀ i, ∑ j, |R i j| ≤ δ)
    (v : ι → ℝ) :
    |quadratic R v| ≤ δ * squareEnergy v := by
  classical
  have hterm (i j : ι) :
      |v i * R i j * v j| ≤
        (|R i j| * (v i) ^ 2 + |R i j| * (v j) ^ 2) / 2 := by
    calc
      |v i * R i j * v j| = |R i j| * |v i * v j| := by
        simp only [abs_mul]
        ring
      _ ≤ |R i j| * (((v i) ^ 2 + (v j) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (abs_mul_le_mean_square (v i) (v j))
          (abs_nonneg (R i j))
      _ = (|R i j| * (v i) ^ 2 + |R i j| * (v j) ^ 2) / 2 := by ring
  have hfirst :
      (∑ i, ∑ j, |R i j| * (v i) ^ 2) ≤ δ * squareEnergy v := by
    calc
      (∑ i, ∑ j, |R i j| * (v i) ^ 2) =
          ∑ i, (∑ j, |R i j|) * (v i) ^ 2 := by
            simp only [Finset.sum_mul]
      _ ≤ ∑ i, δ * (v i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg (v i))
      _ = δ * squareEnergy v := by
        simp only [squareEnergy, Finset.mul_sum]
  have hsecond :
      (∑ i, ∑ j, |R i j| * (v j) ^ 2) ≤ δ * squareEnergy v := by
    calc
      (∑ i, ∑ j, |R i j| * (v j) ^ 2) =
          ∑ j, ∑ i, |R i j| * (v j) ^ 2 := Finset.sum_comm
      _ = ∑ j, ∑ i, |R j i| * (v j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [hsymm i j]
      _ ≤ δ * squareEnergy v := hfirst
  calc
    |quadratic R v| ≤ ∑ i, ∑ j, |v i * R i j * v j| := by
      unfold quadratic
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j,
        (|R i j| * (v i) ^ 2 + |R i j| * (v j) ^ 2) / 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ((∑ i, ∑ j, |R i j| * (v i) ^ 2) +
        (∑ i, ∑ j, |R i j| * (v j) ^ 2)) / 2 := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ δ * squareEnergy v := by linarith

theorem quadratic_add (M R : ι → ι → ℝ) (v : ι → ℝ) :
    quadratic (fun i j => M i j + R i j) v =
      quadratic M v + quadratic R v := by
  unfold quadratic
  simp only [mul_add, add_mul, Finset.sum_add_distrib]

theorem perturbation_lower_bound
    (M R : ι → ι → ℝ) (γ δ : ℝ)
    (hsymm : ∀ i j, R i j = R j i)
    (hrow : ∀ i, ∑ j, |R i j| ≤ δ)
    (v : ι → ℝ)
    (hbase : γ * squareEnergy v ≤ quadratic M v) :
    (γ - δ) * squareEnergy v ≤
      quadratic (fun i j => M i j + R i j) v := by
  have hb := abs_quadratic_le_of_abs_row_sum R δ hsymm hrow v
  have hr := (abs_le.mp hb).1
  rw [quadratic_add]
  nlinarith

theorem nonneg_after_perturbation
    (M R : ι → ι → ℝ) (γ δ : ℝ)
    (hsymm : ∀ i j, R i j = R j i)
    (hrow : ∀ i, ∑ j, |R i j| ≤ δ)
    (hmargin : δ ≤ γ)
    (hbase : ∀ v, γ * squareEnergy v ≤ quadratic M v) :
    ∀ v, 0 ≤ quadratic (fun i j => M i j + R i j) v := by
  intro v
  have h := perturbation_lower_bound M R γ δ hsymm hrow v (hbase v)
  have he := squareEnergy_nonneg v
  nlinarith

theorem sum_centered_eq_zero [Nonempty ι] (a : ι → ℝ) :
    (∑ i, (a i - (∑ j, a j) / (Fintype.card ι : ℝ))) = 0 := by
  classical
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem affine_normalization
    (c a_z μ b k x_z : ℝ) (a x : ι → ℝ) :
    c + a_z * x_z + (∑ i, a i * x i) =
      c + b * a_z + (k - b) * μ + (∑ i, (a i - μ) * x i) +
        (a_z - μ) * (x_z - b) + μ * ((x_z + ∑ i, x i) - k) := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

end W38.CubicPsd
