import FormalConjectures.ErdosProblems.«661»
import Mathlib.Tactic

open Finset

namespace Fleet661

theorem affineOuterDet (x y u v t : ℝ) :
    ((1-t)*x^2+t*u^2)*((1-t)*y^2+t*v^2) -
      ((1-t)*x*y+t*u*v)^2 = t*(1-t)*(x*v-y*u)^2 := by
  ring

theorem affineOuterLine_rankOne (x y u v t : ℝ)
    (hcross : x*v-y*u ≠ 0)
    (h : ((1-t)*x^2+t*u^2)*((1-t)*y^2+t*v^2) -
      ((1-t)*x*y+t*u*v)^2 = 0) : t = 0 ∨ t = 1 := by
  rw [affineOuterDet] at h
  rcases mul_eq_zero.mp h with h' | h'
  · rcases mul_eq_zero.mp h' with ht | ht
    · exact Or.inl ht
    · exact Or.inr (by linarith)
  · exact False.elim ((pow_ne_zero 2 hcross) h')

theorem affineGram_two_collision_relations
    (p q r u v w a b c : ℝ)
    (h1 : p*a+q*b+r*c = 0) (h2 : u*a+v*b+w*c = 0) :
    (p*v-q*u)*a = (q*w-r*v)*c ∧
    (p*v-q*u)*b = (r*u-p*w)*c := by
  constructor
  · linear_combination v*h1-q*h2
  · linear_combination p*h2-u*h1

def eisensteinSquaredDelta (p q : ℤ × ℤ) : ℤ :=
  (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2

def eisensteinCrossPalette (A B : Finset (ℤ × ℤ)) : Finset ℤ :=
  (A ×ˢ B).image fun p => eisensteinSquaredDelta p.1 p.2

def eisensteinTwelveA : Finset (ℤ × ℤ) :=
  {(0,0),(1,-2),(1,1),(2,-1),(2,2),(3,-3),(3,0),(4,-2),(4,1),(5,-4),(5,-1),(6,-3)}

def eisensteinTwelveB : Finset (ℤ × ℤ) :=
  {(1,-1),(1,0),(2,-2),(2,0),(2,1),(3,-2),(3,-1),(3,1),(4,-3),(4,-1),(4,0),(5,-3)}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem eisensteinTwelve_certificate :
    eisensteinTwelveA.card = 12 ∧ eisensteinTwelveB.card = 12 ∧
    Disjoint eisensteinTwelveA eisensteinTwelveB ∧
    eisensteinCrossPalette eisensteinTwelveA eisensteinTwelveB = {1,4,7,13,16,19} := by
  decide

end Fleet661
