import Mathlib

namespace Erdos661CircleFiberResearch

def detRows (a b c d e f g h i : ℤ) : ℤ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem ellipse_det_identity (rx ry alpha beta s₁ t₁ s₂ t₂ s₃ t₃ : ℤ)
    (h₁ : rx^2*s₁^2+ry^2*t₁^2 = -2*alpha*s₁-2*beta*t₁)
    (h₂ : rx^2*s₂^2+ry^2*t₂^2 = -2*alpha*s₂-2*beta*t₂)
    (h₃ : rx^2*s₃^2+ry^2*t₃^2 = -2*alpha*s₃-2*beta*t₃) :
    rx^2*detRows s₁ t₁ (s₁^2) s₂ t₂ (s₂^2) s₃ t₃ (s₃^2) +
      ry^2*detRows s₁ t₁ (t₁^2) s₂ t₂ (t₂^2) s₃ t₃ (t₃^2) = 0 := by
  calc
    _ = detRows s₁ t₁ (rx^2*s₁^2+ry^2*t₁^2)
          s₂ t₂ (rx^2*s₂^2+ry^2*t₂^2)
          s₃ t₃ (rx^2*s₃^2+ry^2*t₃^2) := by unfold detRows; ring
    _ = detRows s₁ t₁ (-2*alpha*s₁-2*beta*t₁)
          s₂ t₂ (-2*alpha*s₂-2*beta*t₂)
          s₃ t₃ (-2*alpha*s₃-2*beta*t₃) := by rw [h₁,h₂,h₃]
    _ = 0 := by unfold detRows; ring

theorem rectangle_factor (d : ℝ) (hd : 0 ≤ d) :
    27*(1+d)^2*(1-d) ≤ 32 := by
  have h : 0 ≤ (3*d-1)^2*(3*d+5) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  calc
    27*(1+d)^2*(1-d) = 32-(3*d-1)^2*(3*d+5) := by ring
    _ ≤ 32 := by linarith

theorem shell_reflection_symm (x y u v a b : ℤ) :
    (x+u-a)^2+(y+v-b)^2 = (u+x-a)^2+(v+y-b)^2 := by ring

end Erdos661CircleFiberResearch
