import Chords
import Vieta

namespace SixInputs
open IntegralChords Vieta

private theorem cubic (a b c x:Int) : a*b*c*x^3+(a*b+a*c+b*c)*x^2+(a+b+c)*x+1 = (1+a*x)*(1+b*x)*(1+c*x) := by grind

private theorem reordered (a b c k:Int) : (a*b*c)*k=k*a*b*c := by grind

/-- Any rational line meeting a split cubic at three distinct positive integral marks
forces a rational square ratio between two coefficients. The denominator of the line
is arbitrary. -/
theorem chord_square_ratio (a b c u v w m n d : Int)
    (ha:0<a) (hab:a≤b) (hbc:b≤c) (huv:u≠v) (hvw:v≠w) (huw:u≠w) (hd:d≠0)
    (h₁:d^2*((1+a*u)*(1+b*u)*(1+c*u))=(m*u+n)^2)
    (h₂:d^2*((1+a*v)*(1+b*v)*(1+c*v))=(m*v+n)^2)
    (h₃:d^2*((1+a*w)*(1+b*w)*(1+c*w))=(m*w+n)^2) : Pair a b c := by
  let A:=a*b*c
  let B:=a*b+a*c+b*c
  let C:=a+b+c
  let S:=u+v+w
  let T:=u*v+u*w+v*w
  let P:=u*v*w
  obtain ⟨hs,ht,hp⟩:=chord_equations A B C u v w m n d huv hvw huw
    (by dsimp only [A,B,C]; rw [cubic]; exact h₁)
    (by dsimp only [A,B,C]; rw [cubic]; exact h₂)
    (by dsimp only [A,B,C]; rw [cubic]; exact h₃)
  have h:=secant_constraint A B C S T P m n d hd hs ht hp
  have eqn:=integral_vieta A B C S T P h
  apply coefficient_square_class ha hab hbc (k:=4*S+2*C*T+4*B*P+A*(4*S*P-T^2))
  unfold Invariant
  exact eqn.trans (reordered a b c _)

#print axioms chord_square_ratio
end SixInputs
