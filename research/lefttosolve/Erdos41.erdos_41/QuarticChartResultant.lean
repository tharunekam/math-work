module

prelude
public import Init.Grind

@[expose] public section
namespace Erdos41.QuarticChartResultant
open Lean.Grind

variable {K : Type} [CommRing K]

def f (x y : K) : K := x^2+35*x*y+y^2
def g (x y : K) : K := x^3+165*x^2*y+210*x*y^2+y^3
def h (x y : K) : K := 55*x^2+252*x*y+9*y^2

/-- The three homogeneous coefficient equations have no projective solution
with nonzero second coordinate over a field, in any characteristic. This
identity is even valid in an arbitrary commutative ring. -/
theorem nilpotent (x y : K) (hf : f x y=0) (hg : g x y=0) (hh : h x y=0) : y^4=0 := by
  have l : y^2*(4341*x+129*y)=0 := calc
    _ = (x+130*y)*f x y-g x y := by unfold f g; grind only
    _ = 0 := by rw [hf,hg]; grind only
  have m : y*(1673*x+46*y)=0 := calc
    _ = 55*f x y-h x y := by unfold f h; grind only
    _ = 0 := by rw [hf,hh]; grind only
  have a : (-738693:K)*y^4=0 := calc
    _ = y^2*4341^2*f x y-(y^2*(4341*x+129*y))*(4341*x+(35*4341-129)*y) := by
      unfold f
      grind only
    _ = 0 := by rw [hf,l]; grind only
  have b : (107515:K)*y^4=0 := calc
    _ = y^2*1673^2*f x y-(y*(1673*x+46*y))*(y*(1673*x+(35*1673-46)*y)) := by
      unfold f
      grind only
    _ = 0 := by rw [hf,m]; grind only
  calc
    _ = 39298*((-738693:K)*y^4)+270001*((107515:K)*y^4) := by grind only
    _ = 0 := by rw [a,b]; grind only

theorem affine (x : K) (hf : f x 1=0) (hg : g x 1=0) (hh : h x 1=0) : (1:K)=0 := by
  have h₁ := nilpotent x 1 hf hg hh
  grind only

structure Residue (K : Type) where
  c0 : K
  c1 : K
  c2 : K
  c3 : K

/-- Remainder of X^n modulo X^4-aX-b over any coefficient ring. -/
def residue (a b : K) : Nat → Residue K
  | 0 => ⟨1,0,0,0⟩
  | n+1 =>
    let u := residue a b n
    ⟨b*u.c3,u.c0+a*u.c3,u.c1,u.c2⟩

def evaluate (t : K) (u : Residue K) : K :=
  u.c0+u.c1*t+u.c2*t^2+u.c3*t^3

theorem correct (a b t : K) (ht : t^4=a*t+b) (n : Nat) :
    evaluate t (residue a b n)=t^n := by
  induction n with
  | zero => simp only [residue,evaluate]; grind only
  | succ n ih =>
    let c := residue a b n
    change b*c.c3+(c.c0+a*c.c3)*t+c.c1*t^2+c.c2*t^3=t^(n+1)
    have eq : b*c.c3+(c.c0+a*c.c3)*t+c.c1*t^2+c.c2*t^3 =
        (c.c0+c.c1*t+c.c2*t^2+c.c3*t^3)*t := by
      have r : (c.c0+c.c1*t+c.c2*t^2+c.c3*t^3)*t=
          c.c0*t+c.c1*t^2+c.c2*t^3+c.c3*t^4 := by grind only
      rw [r,ht]
      grind only
    have e : (c.c0+c.c1*t+c.c2*t^2+c.c3*t^3)=t^n := ih
    rw [eq,e,Semiring.pow_succ]

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

theorem coefficients (a b : K) :
    (residue a b 26).c2=f (a^4) (b^3) ∧
    (residue a b 27).c3=f (a^4) (b^3) ∧
    (residue a b 38).c2=g (a^4) (b^3) ∧
    (residue a b 38).c3=(a*b^2)*h (a^4) (b^3) := by
  simp only [residue,f,g,h]
  constructor
  · grind only
  constructor
  · grind only
  constructor <;> grind only

/-- When a and b are nonzero in a field, multiplication by a*b^2 is
injective and b^12 is nonzero. The explicit hypotheses also permit
specialization to any integral domain. -/
theorem excludes (a b : K) (cancel : ∀z : K,(a*b^2)*z=0 → z=0) (nonzero : b^12≠0)
    (low : (residue a b 26).c2=0 ∨ (residue a b 27).c3=0)
    (high2 : (residue a b 38).c2=0) (high3 : (residue a b 38).c3=0) : False := by
  obtain ⟨a26,a27,a38,b38⟩ := coefficients a b
  have ff : f (a^4) (b^3)=0 := low.elim (fun x => a26.symm.trans x) (fun x => a27.symm.trans x)
  have gg := a38.symm.trans high2
  have hh := cancel _ (b38.symm.trans high3)
  have vanish := nilpotent (a^4) (b^3) ff gg hh
  apply nonzero
  have eq : b^12=(b^3)^4 := by grind only
  exact eq.trans vanish

end Erdos41.QuarticChartResultant
#print axioms Erdos41.QuarticChartResultant.nilpotent
#print axioms Erdos41.QuarticChartResultant.affine
#print axioms Erdos41.QuarticChartResultant.correct
#print axioms Erdos41.QuarticChartResultant.coefficients
#print axioms Erdos41.QuarticChartResultant.excludes
