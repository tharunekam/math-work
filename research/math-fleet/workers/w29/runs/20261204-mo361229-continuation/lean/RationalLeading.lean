import BirationalPointBound

namespace ProfiniteDomain.PointBounds

open scoped nonZeroDivisors

/-- A point of affine space over K is precisely its tuple of coordinates. -/
noncomputable def affineSpacePoints (k K : Type*) [CommRing k] [CommRing K] [Algebra k K]
    (n : ℕ) : (MvPolynomial (Fin n) k →ₐ[k] K) ≃ (Fin n → K) where
  toFun f i := f (MvPolynomial.X i)
  invFun xs := MvPolynomial.aeval xs
  left_inv f := MvPolynomial.algHom_ext fun i => by simp
  right_inv xs := funext fun i => by simp

/-- Relative half-unit accuracy follows from two integer inequalities. -/
theorem half_error_of_power_bounds (N q C d : ℕ) (hq : 0 < q) (hC : 2 * C < q)
    (hi : N ≤ q ^ (d + 1) + C * q ^ d) (lo : q ^ (d + 1) ≤ N + C * q ^ d) :
    |(N : ℝ) / (q : ℝ) ^ (d + 1) - 1| < 1 / 2 := by
  have Q : 0 < (q : ℝ) := by exact_mod_cast hq
  have D : 0 < (q : ℝ) ^ (d + 1) := pow_pos Q _
  have Cq : 2 * (C : ℝ) < q := by exact_mod_cast hC
  have err : 2 * ((C : ℝ) * (q : ℝ) ^ d) < (q : ℝ) ^ (d + 1) := by
    rw [pow_succ]
    nlinarith only [mul_lt_mul_of_pos_right Cq (pow_pos Q d)]
  have h₁ : (N : ℝ) ≤ (q : ℝ) ^ (d + 1) + C * (q : ℝ) ^ d := by exact_mod_cast hi
  have h₂ : (q : ℝ) ^ (d + 1) ≤ N + C * (q : ℝ) ^ d := by exact_mod_cast lo
  have upper : (N : ℝ) / (q : ℝ) ^ (d + 1) < 3 / 2 :=
    (div_lt_iff₀ D).mpr (by linarith only [h₁, err])
  have lower : (1 / 2 : ℝ) < (N : ℝ) / (q : ℝ) ^ (d + 1) :=
    (lt_div_iff₀ D).mpr (by linarith only [h₂, err])
  exact abs_lt.mpr ⟨by linarith only [lower], by linarith only [upper]⟩

/-- Rational leading term on an actual common principal chart with affine space.
The constant is independent of the field extension. -/
theorem affine_chart_half_error (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) (a : A) (ha : a ∈ A⁰)
    (b : MvPolynomial (Fin (d + 1)) k) (hb : b ≠ 0)
    (dim : ringKrullDim A = (d : WithBot ℕ∞) + 1)
    (chart : Localization.Away a ≃ₐ[k] Localization.Away b) :
    ∃ C : ℕ, ∀ (K : Type) [Field K] [Algebra k K] [Finite K], 2 * C < Nat.card K →
      |(Nat.card (A →ₐ[k] K) : ℝ) / (Nat.card K : ℝ) ^ (d + 1) - 1| < 1 / 2 := by
  let B := MvPolynomial (Fin (d + 1)) k
  have db : ringKrullDim B = (d : WithBot ℕ∞) + 1 := by
    simp [B, ringKrullDim_eq_zero_of_field]
  obtain ⟨C, hC⟩ := common_principal_open_point_bound k A B a b ha
    (mem_nonZeroDivisors_of_ne_zero hb) d dim db chart
  refine ⟨C, ?_⟩
  intro K _ _ _ hlarge
  have space : Nat.card (B →ₐ[k] K) = Nat.card K ^ (d + 1) := by
    exact (Nat.card_congr (affineSpacePoints k K (d+1))).trans
      (by rw [Nat.card_fun, Nat.card_fin])
  obtain ⟨hi, lo⟩ := hC K
  rw [space] at hi lo
  exact half_error_of_power_bounds _ _ C d Nat.card_pos hlarge hi lo

end ProfiniteDomain.PointBounds
