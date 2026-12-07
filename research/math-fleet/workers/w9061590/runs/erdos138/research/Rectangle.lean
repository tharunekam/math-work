import Mathlib

namespace Erdos138Rectangle

open Finset

noncomputable section

abbrev Pair (n : ℕ) := Fin n × Fin n

/-- The difference of two coordinates in `[0,n)` translated by `n`. -/
def naturalPoint (n : ℕ) (u : Pair n) : ℕ := n + u.1.val - u.2.val

def point {P : ℕ} (n : ℕ) (u : Pair n) : ZMod P :=
  (n : ZMod P) + (u.1.val : ZMod P) - (u.2.val : ZMod P)

theorem cast_naturalPoint {P : ℕ} (n : ℕ) (u : Pair n) :
    (naturalPoint n u : ZMod P) = point n u := by
  have le : u.2.val ≤ n + u.1.val := by have := u.2.isLt; omega
  simp only [naturalPoint, Nat.cast_sub le, Nat.cast_add, point]

theorem point_bounds (n : ℕ) (u : Pair n) : 1 ≤ naturalPoint n u ∧ naturalPoint n u < 2 * n := by
  have := u.1.isLt
  have := u.2.isLt
  unfold naturalPoint
  omega

/-- A triangle of width `2n-1`, represented by the autocorrelation of an interval. -/
def triangle {P : ℕ} [NeZero P] (n : ℕ) (x : ZMod P) : ℝ :=
  (n : ℝ)⁻¹ * ∑ u : Pair n, if x = point n u then (1 : ℝ) else 0

theorem triangle_nonneg {P : ℕ} [NeZero P] (n : ℕ) (x : ZMod P) : 0 ≤ triangle n x := by
  unfold triangle
  exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

theorem pair_of_positive {P : ℕ} [NeZero P] {n : ℕ} {x : ZMod P} (hx : 0 < triangle n x) :
    ∃ u : Pair n, x = point n u := by
  classical
  by_contra none
  have miss (u : Pair n) : x ≠ point n u := fun eq => none ⟨u, eq⟩
  simp [triangle, miss] at hx

/-- Integration against a triangle is the sum over its defining difference pairs. -/
theorem triangle_sum {P : ℕ} [NeZero P] (n : ℕ) (f : ZMod P → ℝ) :
    ∑ x : ZMod P, triangle n x * f x = (n : ℝ)⁻¹ * ∑ u : Pair n, f (point n u) := by
  classical
  calc
    _ = (n : ℝ)⁻¹ * ∑ x : ZMod P, ∑ u : Pair n,
          (if x = point n u then (1 : ℝ) else 0) * f x := by
        simp only [triangle, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      simp [ite_mul]

theorem triangle_mass {P : ℕ} [NeZero P] (n : ℕ) : ∑ x : ZMod P, triangle n x = n := by
  have h := triangle_sum (P := P) n (fun _ => 1)
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h
  by_cases hn : n = 0
  · simpa [hn] using h
  · have nz : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [h]
    field_simp

/-- Total mass of the rectangle in cyclic coordinates. -/
theorem rectangle_mass {P : ℕ} [NeZero P] (L H : ℕ) :
    ∑ x : ZMod P, ∑ r : ZMod P, triangle L x * triangle H r = (L : ℝ) * H := by
  simp_rw [← Finset.mul_sum, triangle_mass]
  rw [← Finset.sum_mul, triangle_mass]

/-- The rectangle sum before normalization, with no character estimates or limiting process. -/
theorem rectangle_sum {P : ℕ} [NeZero P] (L H : ℕ) (f : ZMod P → ZMod P → ℝ) :
    ∑ x : ZMod P, ∑ r : ZMod P, triangle L x * triangle H r * f x r =
      (L : ℝ)⁻¹ * (H : ℝ)⁻¹ * ∑ u : Pair L, ∑ v : Pair H, f (point L u) (point H v) := by
  calc
    _ = ∑ x : ZMod P, triangle L x * ∑ r : ZMod P, triangle H r * f x r := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [triangle_sum]
      simp_rw [triangle_sum]
      rw [← Finset.mul_sum, mul_assoc]

theorem arithmetic_budget (M k : ℕ) : 2 * (M / 4) + 2 * k * (M / 4 / k) ≤ M := by
  have hk := Nat.mul_div_le (M / 4) k
  have hM := Nat.mul_div_le M 4
  rw [mul_assoc]
  omega

/-- Both cyclic coordinates have positive natural representatives and give a progression in `[1,M]`. -/
theorem rectangle_support {P : ℕ} [NeZero P] {M k L H : ℕ} {x r : ZMod P}
    (budget : 2 * L + 2 * k * H ≤ M) (hx : 0 < triangle L x) (hr : 0 < triangle H r) :
    ∃ b d : ℕ, 0 < d ∧ (b : ZMod P) = x ∧ (d : ZMod P) = r ∧
      ∀ j < k, 1 ≤ b + j * d ∧ b + j * d ≤ M := by
  obtain ⟨u, rfl⟩ := pair_of_positive hx
  obtain ⟨v, rfl⟩ := pair_of_positive hr
  obtain ⟨bx, bx'⟩ := point_bounds L u
  obtain ⟨dr, dr'⟩ := point_bounds H v
  refine ⟨naturalPoint L u, naturalPoint H v, dr, cast_naturalPoint L u, cast_naturalPoint H v, ?_⟩
  intro j hj
  refine ⟨by omega, ?_⟩
  calc
    _ ≤ 2 * L + k * (2 * H) := Nat.add_le_add bx'.le (Nat.mul_le_mul hj.le dr'.le)
    _ = 2 * L + 2 * k * H := by ring
    _ ≤ M := budget

#print axioms rectangle_sum
#print axioms rectangle_support
end
end Erdos138Rectangle
