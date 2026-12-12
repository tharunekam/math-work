import Mathlib
namespace Fleet661SparseDiagonal
theorem normalized_affine_square (c R S X Y : ℤ) :
    (c*S+R*X)^2+(R*Y)^2 =
      (c*S)^2+R*(2*c*S*X)+R^2*(X^2+Y^2) := by ring

theorem affine_square_congruence_witness (c R S X Y : ℤ) :
    R^2 ∣ ((c*S+R*X)^2+(R*Y)^2)-((c*S)^2+R*(2*c*S*X)) := by
  refine ⟨X^2+Y^2, ?_⟩
  ring

theorem local_diagonal_difference (c R x y u v : ℤ) :
    (c+R*x)^2+(R*y)^2-((c+R*u)^2+(R*v)^2) =
      R*(2*c*(x-u))+R^2*(x^2+y^2-u^2-v^2) := by ring

theorem scalar_vertical_two (X Y Z : ℤ)
    (h : X^2+Y^2=X^2+Z^2) : Y=Z ∨ Y= -Z := by
  have hz : (Y-Z)*(Y+Z)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h1 | h2
  · left; omega
  · right; omega
end Fleet661SparseDiagonal
