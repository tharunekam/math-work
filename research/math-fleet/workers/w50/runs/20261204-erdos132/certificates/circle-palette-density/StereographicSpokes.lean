import Mathlib

namespace Erdos132.StereographicSpokes

abbrev Site := ℝ × ℝ

def point (t : ℝ) : Site :=
  ((1-t^2)/(1+t^2), 2*t/(1+t^2))

def normSq (p : Site) : ℝ := p.1^2+p.2^2

def spoke (p : Site) (t : ℝ) : ℝ :=
  (p.1-(point t).1)^2+(p.2-(point t).2)^2

/-- Five fixed monomials in the stereographic coordinate functions, with a
physical observer pair furnishing the five coefficients. -/
def relation {K : Type*} [CommRing K]
    (a b c d e x y : K) : K :=
  a*(1-x^2)*(1+y^2) + b*(2*x)*(1+y^2)
    + c*(1-y^2)*(1+x^2) + d*(2*y)*(1+x^2) + e*(1+x^2)*(1+y^2)

theorem on_circle (t : ℝ) : normSq (point t)=1 := by
  have ht : (1+t^2 : ℝ) ≠ 0 := by positivity
  dsimp [normSq,point]
  field_simp [ht] <;> ring

theorem cleared (p q : Site) (x y : ℝ) :
    relation (2*p.1) (2*p.2) (-(2*q.1)) (-(2*q.2)) (normSq q-normSq p) x y
      = (1+x^2)*(1+y^2)*(spoke q y-spoke p x) := by
  have hx : (1+x^2 : ℝ) ≠ 0 := by positivity
  have hy : (1+y^2 : ℝ) ≠ 0 := by positivity
  dsimp [relation,normSq,spoke,point]
  field_simp [hx,hy] <;> ring

theorem equal_spokes_iff (p q : Site) (x y : ℝ) :
    spoke p x=spoke q y ↔
      relation (2*p.1) (2*p.2) (-(2*q.1)) (-(2*q.2)) (normSq q-normSq p) x y=0 := by
  rw [cleared]
  have nz : (1+x^2)*(1+y^2) ≠ (0:ℝ) := by positivity
  constructor
  · intro same
    rw [same,sub_self,mul_zero]
  · intro zero
    exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)).symm

/-- At a complex pole of the first chart the two other coefficients disappear.
The surviving factor is nonzero for a noncentral real observer. -/
theorem first_pole (a b c d e y u : ℂ) (hu : u^2 = -1) :
    relation a b c d e u y = 2*(a+b*u)*(1+y^2) := by
  dsimp [relation]
  rw [hu]
  ring

theorem second_pole (a b c d e x u : ℂ) (hu : u^2 = -1) :
    relation a b c d e x u = 2*(c+d*u)*(1+x^2) := by
  dsimp [relation]
  rw [hu]
  ring

theorem pole_amplitude (a b : ℝ) (noncentral : a≠0 ∨ b≠0) :
    (a:ℂ)+(b:ℂ)*Complex.I≠0 ∧ (a:ℂ)-(b:ℂ)*Complex.I≠0 := by
  constructor <;> intro zero
  all_goals
    have r := congrArg Complex.re zero
    have i := congrArg Complex.im zero
    simp at r i
    rcases noncentral with contra|contra <;> apply contra <;> linarith

#print axioms on_circle
#print axioms cleared
#print axioms equal_spokes_iff
#print axioms first_pole
#print axioms second_pole
#print axioms pole_amplitude

end Erdos132.StereographicSpokes
