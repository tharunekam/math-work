import Mathlib

namespace W9061577.RatioThreeTorsion

def jacConst (A B N : ℚ) : ℚ := A^2 + A*B^3 - 27*A^2*N^2/4

def tangentEq (A B N r : ℚ) : ℚ :=
  (A*B)^2 + 18*A*B*r^4 - 27*r^8 - 4*jacConst A B N*r^2

theorem tangent_condition (A B N r d : ℚ)
    (h₂ : -3*A*B - 6*r*d = 27*r^4)
    (h₃ : d^2 - jacConst A B N = 27*r^6) :
    tangentEq A B N r = 0 := by
  unfold tangentEq
  linear_combination -(A*B + 9*r^4 - 2*r*d)/3 * h₂ + 4*r^2 * h₃

def leading (N t : ℚ) : ℚ := (27*N^2-4)*t^2+1
def middle (t : ℚ) : ℚ := 18*t^4-4*t^2
def quad (N t q : ℚ) : ℚ := leading N t*q^2 + middle t*q - 27*t^8

theorem normalize (A B N r : ℚ) (hB : B ≠ 0)
    (h : tangentEq A B N r = 0) : quad N (r/B) (A/B^3) = 0 := by
  have H : B^8*quad N (r/B) (A/B^3) = tangentEq A B N r := by
    unfold quad leading middle tangentEq jacConst
    field_simp [hB] <;> ring
  exact (mul_eq_zero.mp (H.trans h)).resolve_left (pow_ne_zero _ hB)

theorem complete_square (N t q : ℚ) (h : quad N t q=0) :
    (2*leading N t*q + middle t)^2 =
      16*t^4*((1-3*t^2)^3+(27*N/2)^2*t^6) := by
  unfold quad leading middle at *
  linear_combination 4*((27*N^2-4)*t^2+1)*h

theorem fixed_mordell (t q : ℚ) (ht : t ≠ 0) (h : quad 210768 t q=0) :
    ∃ X Y : ℚ, Y^2=X^3+13173^2 ∧ 36*X+3=(1/t)^2 := by
  have H := complete_square 210768 t q h
  let b := 2*leading 210768 t*q + middle t
  have H' : b^2 = 16*t^4*((1-3*t^2)^3+2845368^2*t^6) := by
    dsimp [b]
    norm_num at H ⊢
    exact H
  refine ⟨(1-3*t^2)/(36*t^2), b/(864*t^5), ?_, ?_⟩
  · field_simp [ht]
    nlinarith only [H']
  · field_simp [ht] <;> ring

theorem no_three_mod_three :
    ∀ A B r : ZMod 3, A=B → B ≠ 0 →
      (A*B)^2 + 18*A*B*r^4 - 27*r^8 - 4*(A^2 + A*B^3)*r^2 ≠ 0 := by
  decide

end W9061577.RatioThreeTorsion
