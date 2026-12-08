import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Erdos132.PentagonMoments

def m₂ (t : ℝ) : ℝ := 1 + 4*t + t^2
def m₃ (t : ℝ) : ℝ := 1 + 9*t + 9*t^2 + t^3
def m₄ (t : ℝ) : ℝ := 1 + 16*t + 36*t^2 + 16*t^3 + t^4

/-- With four common squared spokes, the first four pentagonal moments fix
the sum and squared difference of the two observer squared radii. -/
theorem four_common_spokes {t s x y : ℝ} (hne : x ≠ y)
    (h₁ : x-y = 5*(t-s)) (h₂ : x^2-y^2 = 5*(m₂ t-m₂ s))
    (h₃ : x^3-y^3 = 5*(m₃ t-m₃ s))
    (h₄ : x^4-y^4 = 5*(m₄ t-m₄ s)) :
    5*(t+s) = 7 ∧ 5*(t-s)^2 = 1 := by
  have hd : t-s ≠ 0 := by intro e; apply hne; linarith
  unfold m₂ at h₂
  have prod : (x+y-(t+s+4))*(5*(t-s)) = 0 := by
    linear_combination h₂ - (x+y)*h₁
  have sum := (mul_eq_zero.mp prod).resolve_right (mul_ne_zero (by norm_num) hd)
  have hx : x = (t+s+4+5*(t-s))/2 := by linarith
  have hy : y = (t+s+4-5*(t-s))/2 := by linarith
  rw [hx,hy] at h₃ h₄
  unfold m₃ at h₃
  unfold m₄ at h₄
  have e₃ : (t-s)*(1-(t+s)+2*(t-s)^2) = 0 := by
    linear_combination (1/15 : ℝ)*h₃
  have e₄ : (t-s)*(-12*(t+s)^2-24*(t+s)+32+(24*(t+s)+92)*(t-s)^2) = 0 := by
    linear_combination (2/5 : ℝ)*h₄
  have p₃ := (mul_eq_zero.mp e₃).resolve_left hd
  have p₄ := (mul_eq_zero.mp e₄).resolve_left hd
  have total : 5*(t+s) = 7 := by
    linear_combination (1/2 : ℝ)*p₄ - (6*(t+s)+23)*p₃
  exact ⟨total, by linarith⟩

/-- Matching two high spokes to two axial spokes determines the signed radius. -/
theorem matched_radius {x y X Y k r a b : ℝ}
    (h₁ : (x-X)^2+k*(y-Y)^2 = 4*(1+r^2-a*r))
    (h₂ : (x-X)^2+k*(y+Y)^2 = 4*(1+r^2-b*r)) :
    (b-a)*r = -k*Y*y := by
  linear_combination (h₂-h₁)/4

/-- Away from the symmetry axis, the residual equation is linear in y after
a direction and a common axial scale are fixed. -/
theorem matched_direction {x y X Y k r a v l : ℝ} (nonaxial : y ≠ 0)
    (pin : X^2+k*Y^2=4) (hx : x=v*y) (hr : r=l*y)
    (match₁ : (x-X)^2+k*(y-Y)^2=4*(1+r^2-a*r)) :
    (v^2+k-4*l^2)*y = 2*X*v+2*k*Y-4*a*l := by
  rw [hx,hr] at match₁
  have e : ((v^2+k-4*l^2)*y-(2*X*v+2*k*Y-4*a*l))*y=0 := by
    linear_combination match₁-pin
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nonaxial)

#print axioms four_common_spokes
#print axioms matched_radius
#print axioms matched_direction
end Erdos132.PentagonMoments
