prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow
import Init.Data.AC

namespace OMA.A093811Tail

theorem combine_rows {K d x₁ x₂ x₃ w₁ w₂ w₃ : Nat}
    (b₁ : (45^2*9^3)*9^d*x₁ ≤ (9^K*5^d)*w₁)
    (b₂ : (45^2*9^3)*9^d*x₂ ≤ (9^K*5^d)*w₂)
    (b₃ : (45^2*9^3)*9^d*x₃ ≤ (9^K*5^d)*w₃)
    (cap : 2*(w₁+w₂+w₃) ≤ 13*45^2*9^3) :
    2*9^d*(x₁+x₂+x₃) ≤ 13*5^d*9^K := by
  let C : Nat := 45^2*9^3
  have rows := Nat.add_le_add (Nat.add_le_add b₁ b₂) b₃
  simp only [← Nat.mul_add] at rows
  apply Nat.le_of_mul_le_mul_right (c:=C) _ (by decide : 0<C)
  calc
    _ = 2*((45^2*9^3)*9^d*(x₁+x₂+x₃)) := by dsimp [C]; ac_rfl
    _ ≤ 2*((9^K*5^d)*(w₁+w₂+w₃)) := Nat.mul_le_mul_left 2 rows
    _ = (9^K*5^d)*(2*(w₁+w₂+w₃)) := by ac_rfl
    _ ≤ (9^K*5^d)*(13*45^2*9^3) := Nat.mul_le_mul_left _ cap
    _ = _ := by
      change (9^K*5^d)*(13*45^2*9^3) = (13*5^d*9^K)*(45^2*9^3)
      ac_rfl

end OMA.A093811Tail
