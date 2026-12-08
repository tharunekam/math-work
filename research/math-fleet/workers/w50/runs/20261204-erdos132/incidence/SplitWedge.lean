import Mathlib

namespace Erdos132.SplitWedge

theorem orthogonal_pair_antipodal (a b x y z w : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (h₁ : a*x+b*y=0) (h₂ : a*z+b*w=0)
    (hn : x^2+y^2=z^2+w^2)
    (hne : x ≠ z ∨ y ≠ w) : x+z=0 ∧ y+w=0 := by
  have hax : a*((x-z)*(y+w)-(y-w)*(x+z))=0 := by
    linear_combination (y+w)*(h₁-h₂)-(y-w)*(h₁+h₂)
  have hbx : b*((x-z)*(y+w)-(y-w)*(x+z))=0 := by
    linear_combination (x-z)*(h₁+h₂)-(x+z)*(h₁-h₂)
  have hdet : (x-z)*(y+w)-(y-w)*(x+z)=0 := by
    rcases hab with ha | hb
    · exact (mul_eq_zero.mp hax).resolve_left ha
    · exact (mul_eq_zero.mp hbx).resolve_left hb
  have hdot : (x-z)*(x+z)+(y-w)*(y+w)=0 := by
    linear_combination hn
  have hprod : ((x-z)^2+(y-w)^2)*((x+z)^2+(y+w)^2)=0 := by
    calc
      _ = ((x-z)*(x+z)+(y-w)*(y+w))^2+
        ((x-z)*(y+w)-(y-w)*(x+z))^2 := by ring
      _ = 0 := by rw [hdot,hdet]; norm_num
  have hpos : 0 < (x-z)^2+(y-w)^2 := by
    rcases hne with hx | hy
    · have hp : 0 < (x-z)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx)
      nlinarith [sq_nonneg (y-w)]
    · have hp : 0 < (y-w)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy)
      nlinarith [sq_nonneg (x-z)]
  have hs := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
  constructor <;> nlinarith [sq_nonneg (x+z),sq_nonneg (y+w)]

/-- Endpoints are translated to (a,b) and (-a,-b).
Two distinct common D-neighbors are opposite about their midpoint. -/
theorem complement_chord (D a b x y z w : ℝ)
    (hab : a ≠ 0 ∨ b ≠ 0)
    (hne : x ≠ z ∨ y ≠ w)
    (h₁ : (x-a)^2+(y-b)^2=D)
    (h₂ : (x+a)^2+(y+b)^2=D)
    (h₃ : (z-a)^2+(w-b)^2=D)
    (h₄ : (z+a)^2+(w+b)^2=D) :
    ((2*a)^2+(2*b)^2)+((x-z)^2+(y-w)^2)=4*D := by
  have hx : a*x+b*y=0 := by linear_combination (h₂-h₁)/4
  have hz : a*z+b*w=0 := by linear_combination (h₄-h₃)/4
  have hn : x^2+y^2=z^2+w^2 := by
    linear_combination (h₁+h₂-h₃-h₄)/2
  obtain ⟨hxx,hyy⟩ := orthogonal_pair_antipodal a b x y z w hab hx hz hn hne
  have hzx : z = -x := by linarith
  have hwy : w = -y := by linarith
  rw [hzx,hwy]
  linear_combination 2*h₁+2*h₂

theorem wedge_pointwise (d c : ℤ) (hd : 0 ≤ d)
    (hc : 2*c=d*(d-1)) : d-1 ≤ c := by
  by_cases h : d ≤ 1
  · have h' : d=0 ∨ d=1 := by omega
    rcases h' with h' | h' <;> subst d <;> norm_num at * <;> omega
  · have h' : 2 ≤ d := by omega
    nlinarith [mul_nonneg (show 0 ≤ d-1 by omega) (show 0 ≤ d-2 by omega)]

end Erdos132.SplitWedge
#print axioms Erdos132.SplitWedge.orthogonal_pair_antipodal
#print axioms Erdos132.SplitWedge.complement_chord
#print axioms Erdos132.SplitWedge.wedge_pointwise
