import Mathlib

namespace Fleet661

theorem rectangle_equal_sq_orthogonal
    (a₁ a₂ c₁ c₂ b₁ b₂ d₁ d₂ : ℝ)
    (h₁ : (a₁-b₁)^2+(a₂-b₂)^2=(a₁-d₁)^2+(a₂-d₂)^2)
    (h₂ : (c₁-b₁)^2+(c₂-b₂)^2=(c₁-d₁)^2+(c₂-d₂)^2) :
    (a₁-c₁)*(b₁-d₁)+(a₂-c₂)*(b₂-d₂)=0 := by
  nlinarith [h₁, h₂]

theorem rectangle_cancel_product
    (W Y Z H X R A B : ℝ)
    (hY : 0 < Y) (hZ : 0 < Z) (hH : 0 < H)
    (hX : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdiv : W^2 * Y * Z * H^2 ≤ X*R)
    (hx : X ≤ Y*H*A) (hy : R ≤ Z*H*B) :
    W^2 ≤ A*B := by
  have hp : 0 < Y*Z*H^2 := by positivity
  have hm : 0 ≤ Y*H*A := by positivity
  have h : W^2*(Y*Z*H^2) ≤ (A*B)*(Y*Z*H^2) := by
    calc
      W^2*(Y*Z*H^2) = W^2*Y*Z*H^2 := by ring
      _ ≤ X*R := hdiv
      _ ≤ X*(Z*H*B) := mul_le_mul_of_nonneg_left hy hX
      _ ≤ (Y*H*A)*(Z*H*B) := by
        have hR : 0 ≤ Z*H*B := by positivity
        exact mul_le_mul_of_nonneg_right hx hR
      _ = (A*B)*(Y*Z*H^2) := by ring
  by_contra! hn
  exact (not_lt_of_ge h) (mul_lt_mul_of_pos_right hn hp)

end Fleet661
