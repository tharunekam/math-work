import IrrationalGolden

namespace Erdos132.Seven

/-- The three admissible nonfree golden-ratio cases are mutually exclusive.
This reduces the golden-ratio orbit to at most two distinct codes. -/
theorem golden_nonfree_disjoint (x y : ℝ) (hx : 2<x) (hy : x<y)
    (hm : x^2-3*x+1=0) :
    ¬ ((y^2-(2+x)*y+x=0 ∧ y^2-(1+2*x)*y+x=0) ∨
       (y=3*x-1 ∧ y^2-(2+x)*y+x=0) ∨
       (y=3*x-1 ∧ y^2-(1+2*x)*y+x=0)) := by
  rintro (⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩)
  · have h : (x-1)*y=0 := by linear_combination h1-h2
    exact (mul_ne_zero (by linarith only [hx]) (by linarith only [hx,hy])) h
  · subst y
    have h : 8*x-3=0 := by linear_combination h2-6*hm
    linarith only [h,hx]
  · subst y
    have h : 3*x-1=0 := by linear_combination h2-3*hm
    linarith only [h,hx]

end Erdos132.Seven
#print axioms Erdos132.Seven.golden_nonfree_disjoint
