import Mathlib

namespace Fleet661ActiveReciprocal

theorem private_block_obstruction (P H T S : ℝ)
    (hP : 0 ≤ P) (hT : 0 < T) (hS : 0 ≤ S) (hst : S ≤ T)
    (hlarge : 9 * P * T < H) (hbound : H * T ≤ 9 * P * S^2) :
    False := by
  have hsq : S^2 ≤ T^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ T + S by positivity)]
  have hmono : 9 * P * S^2 ≤ 9 * P * T^2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have hstrict : (9 * P * T) * T < H * T :=
    mul_lt_mul_of_pos_right hlarge hT
  nlinarith [hbound.trans hmono, hstrict]

theorem pair_overlap_bound (P Q Q' S G : ℝ)
    (hP : 0 ≤ P) (hS : 0 ≤ S) (hG : S ≤ G)
    (hQ : Q ≤ 9 * P * S^2) (hQ' : Q' ≤ 9 * P * S^2) :
    max Q Q' ≤ 9 * P * G^2 := by
  have hsq : S^2 ≤ G^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hG) (show 0 ≤ G + S by linarith)]
  have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 9 * P by positivity)
  exact max_le (hQ.trans hm) (hQ'.trans hm)

theorem unordered_moduli_from_sum_product (a b c d : ℝ)
    (hs : a + b = c + d) (hp : a*b = c*d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hz : (a-c)*(a-d)=0 := by nlinarith [congrArg (fun x : ℝ => a*x) hs]
  rcases mul_eq_zero.mp hz with h | h
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem conjugate_cross_symmetry (x y u v c s : ℝ) (h : c^2+s^2=1) :
    (x+c*u+s*v)^2+(y+s*u-c*v)^2 =
    x^2+y^2+u^2+v^2+2*(c*(x*u-y*v)+s*(x*v+y*u)) := by
  calc
    _ = x^2+y^2+(c^2+s^2)*(u^2+v^2)+2*(c*(x*u-y*v)+s*(x*v+y*u)) := by ring
    _ = _ := by rw [h]; ring

end Fleet661ActiveReciprocal
