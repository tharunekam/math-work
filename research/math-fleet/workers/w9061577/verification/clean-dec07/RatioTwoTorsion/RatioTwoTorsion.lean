import Mathlib

namespace W9061577.RatioTwoTorsion

def source (A B N X : ℚ) :=
  X^3 - 3*A*B*X + A^2*(1-27*N^2/4)+A*B^3

def transformed (K w q : ℚ) := w^3+(1-3*w)*q-K*q^2/4

theorem normalize (A B N X : ℚ) (hB : B ≠ 0) (h : source A B N X=0) :
    transformed (27*N^2-4) (X/B^2) (A/B^3)=0 := by
  have he : B^6*transformed (27*N^2-4) (X/B^2) (A/B^3) = source A B N X := by
    unfold transformed source
    field_simp [hB]
    ring
  exact (mul_eq_zero.mp (he.trans h)).resolve_left (pow_ne_zero _ hB)

theorem fixed_curve (K w q : ℚ) (h : transformed K w q=0) :
    let U := K*w
    let W := K*(1-3*w-K*q/2)
    W^2=U^3+9*U^2-6*K*U+K^2 ∧ 2*(K-3*U-W)=K^2*q := by
  dsimp only
  unfold transformed at h
  constructor
  · linear_combination -K^3*h
  · ring

theorem finite_products :
    ∀ a b c : Bool,
      let d : ℕ := (if a then 97 else 1)*(if b then 227 else 1)*(if c then 13618069 else 1)
      (d%9=1 ∨ d%9=8) → d=1 ∨ d=299856261311 := by
  decide +kernel

end W9061577.RatioTwoTorsion
