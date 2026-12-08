import Mathlib

namespace Erdos132.MinimumEdgeTwoAnchor

theorem vertical_anchor_sum (x y h : ℝ) :
    (x^2+(y+h)^2)+(x^2+(y-h)^2)=2*(x^2+y^2+h^2) := by ring

theorem vertical_anchor_difference (x y h : ℝ) :
    (x^2+(y+h)^2)-(x^2+(y-h)^2)=4*y*h := by ring

theorem vertical_elimination (x y h U V Q D : ℝ)
    (hD : D=4*h^2) (hU : U=x^2+(y+h)^2)
    (hV : V=x^2+(y-h)^2) (hQ : Q=(x-1/2)^2+y^2) :
    D*(U+V-(D-1)/2-2*Q)^2+(V-U)^2=D*(2*(U+V)-D) := by
  rw [hU,hV,hQ,hD]
  ring

theorem horizontal_anchor_difference (x y : ℝ) :
    ((x+3/2)^2+y^2)-((x-1/2)^2+y^2)=4*x+2 := by ring

theorem mixed_trace (x y h : ℝ) :
    ((4*x)^2+16*y^2+16*h^2-16*(x^2+(y-h)^2))^2=
      16*(4*h^2)*(16*y^2) := by ring

theorem irrational_coefficients (H : ℝ)
    (hirr : ¬ ∃ q : ℚ, H=(q:ℝ)) (a b c d : ℚ)
    (he : (a:ℝ)+(b:ℝ)*H=(c:ℝ)+(d:ℝ)*H) :
    a=c ∧ b=d := by
  have hb : b=d := by
    by_contra hn
    have hnR : (b:ℝ)-(d:ℝ)≠0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast hn
    apply hirr
    refine ⟨(c-a)/(b-d), ?_⟩
    push_cast
    apply (eq_div_iff hnR).2
    nlinarith only [he]
  subst d
  have ha : (a:ℝ)=(c:ℝ) := by linarith
  exact ⟨by exact_mod_cast ha,rfl⟩

theorem two_axis_q (h1 h2 w : ℝ) :
    (((2-w)/4+w*h1*h2)-1/2)^2+((w/2)*(h1+h2))^2=
      w^2*(h1^2+1/4)*(h2^2+1/4) := by ring

theorem two_axis_u (h1 h2 w : ℝ) :
    ((2-w)/4+w*h1*h2)^2+((w/2)*(h1+h2)-h1)^2=
      w^2*(h1^2+1/4)*(h2^2+1/4)+(1-w)*(h1^2+1/4) := by ring

theorem two_axis_v (h1 h2 w : ℝ) :
    ((2-w)/4+w*h1*h2)^2+((w/2)*(h1+h2)-h2)^2=
      w^2*(h1^2+1/4)*(h2^2+1/4)+(1-w)*(h2^2+1/4) := by ring

theorem singleton_fiber_bound (a b c n : ℕ)
    (hn : n=a+b+c) (ha : a=1) (hb : b≤9) (hc : c≤9) : n≤19 := by omega

theorem two_small_fiber_bound (a b c n : ℕ)
    (hn : n=a+b+c) (ha : a=1) (hb : b=1) (hc : c≤9) : n≤11 := by omega

end Erdos132.MinimumEdgeTwoAnchor
#print axioms Erdos132.MinimumEdgeTwoAnchor.vertical_anchor_sum
#print axioms Erdos132.MinimumEdgeTwoAnchor.vertical_anchor_difference
#print axioms Erdos132.MinimumEdgeTwoAnchor.vertical_elimination
#print axioms Erdos132.MinimumEdgeTwoAnchor.horizontal_anchor_difference
#print axioms Erdos132.MinimumEdgeTwoAnchor.mixed_trace
#print axioms Erdos132.MinimumEdgeTwoAnchor.irrational_coefficients
#print axioms Erdos132.MinimumEdgeTwoAnchor.two_axis_q
#print axioms Erdos132.MinimumEdgeTwoAnchor.two_axis_u
#print axioms Erdos132.MinimumEdgeTwoAnchor.two_axis_v
#print axioms Erdos132.MinimumEdgeTwoAnchor.singleton_fiber_bound
#print axioms Erdos132.MinimumEdgeTwoAnchor.two_small_fiber_bound
