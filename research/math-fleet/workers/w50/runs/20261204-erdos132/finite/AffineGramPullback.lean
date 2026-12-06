import Init

namespace Erdos132.AffineGramPullback

open Lean.Grind
variable {R : Type} [CommRing R]

def form (a b c x y : R) : R := a*x^2+b*x*y+c*y^2

def h (_p _q r s b c : R) : R := s^2-b*s*r+c*r^2
def m (p q r s b c : R) : R := -2*s*q+b*(s*p+q*r)-2*c*r*p
def v (p q _r _s b c : R) : R := q^2-b*q*p+c*p^2

private theorem expand (p q r s b c X Y : R) :
    form (h p q r s b c) (m p q r s b c) (v p q r s b c) X Y =
      form 1 b c (s*X-q*Y) (p*Y-r*X) := by unfold form h m v; grind

private theorem inverse_fst (p q r s x y : R) :
    s*(p*x+q*y)-q*(r*x+s*y)=(p*s-q*r)*x := by grind

private theorem inverse_snd (p q r s x y : R) :
    p*(r*x+s*y)-r*(p*x+q*y)=(p*s-q*r)*y := by grind

private theorem homogeneous (b c t x y : R) :
    form 1 b c (t*x) (t*y)=t^2*form 1 b c x y := by unfold form; grind

/-- Pull a normalized quadratic form through the adjugate of the physical
coordinate map. No determinant is inverted in this polynomial identity. -/
theorem transported (p q r s b c x y : R) :
    form (h p q r s b c) (m p q r s b c) (v p q r s b c)
      (p*x+q*y) (r*x+s*y)=(p*s-q*r)^2*form 1 b c x y := by
  rw [expand,inverse_fst,inverse_snd,homogeneous]

/-- If the pullback form is isotropic, its entered coefficients are proportional
to the three entries of the physical Gram matrix. -/
theorem scalar_coefficients (p q r s b c : R)
    (isotropic : h p q r s b c=v p q r s b c) (orthogonal : m p q r s b c=0) :
    (p*s-q*r)^2=h p q r s b c*(p^2+r^2) ∧
    (p*s-q*r)^2*b=h p q r s b c*(2*(p*q+r*s)) ∧
    (p*s-q*r)^2*c=h p q r s b c*(q^2+s^2) := by
  have first := transported p q r s b c 1 0
  have second := transported p q r s b c 0 1
  have sum := transported p q r s b c 1 1
  rw [←isotropic,orthogonal] at first second sum
  unfold form at first second sum
  grind

end Erdos132.AffineGramPullback

#print axioms Erdos132.AffineGramPullback.transported
#print axioms Erdos132.AffineGramPullback.scalar_coefficients
