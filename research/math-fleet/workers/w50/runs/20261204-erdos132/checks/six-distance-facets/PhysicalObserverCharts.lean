import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos132.ObserverCharts

abbrev Point := ℝ × ℝ

noncomputable def norm2 (a : Point) : ℝ := a.1^2+a.2^2

noncomputable def dist2 (a b : Point) : ℝ := (a.1-b.1)^2+(a.2-b.2)^2

noncomputable def A (a b : Point) : ℝ := 2*(b.1-a.1)
noncomputable def B (a b : Point) : ℝ := 2*(b.2-a.2)
noncomputable def det (a b c : Point) : ℝ := A a b*B a c - B a b*A a c
noncomputable def rhs (a b : Point) (da db : ℝ) : ℝ := norm2 b-norm2 a+(da-db)

/-- Subtracting two squared circle equations yields the affine row used
by every signed observer chart. -/
theorem row (a b x : Point) :
    A a b*x.1 + B a b*x.2 = rhs a b (dist2 x a) (dist2 x b) := by
  unfold A B rhs norm2 dist2
  ring

theorem cramer (a b c x : Point) (nz : det a b c ≠0) :
    x.1 = (rhs a b (dist2 x a) (dist2 x b)*B a c -
      B a b*rhs a c (dist2 x a) (dist2 x c))/det a b c ∧
    x.2 = (A a b*rhs a c (dist2 x a) (dist2 x c) -
      A a c*rhs a b (dist2 x a) (dist2 x b))/det a b c := by
  constructor
  · apply (eq_div_iff nz).mpr
    unfold det
    linear_combination B a c * row a b x - B a b * row a c x
  · apply (eq_div_iff nz).mpr
    unfold det
    linear_combination A a b * row a c x - A a c * row a b x

private theorem translated_circum (u v s t x y : ℝ)
    (hu : 2*(u*x+v*y)=u^2+v^2) (hv : 2*(s*x+t*y)=s^2+t^2) :
    4*(u*t-v*s)^2*(x^2+y^2) =
      (u^2+v^2)*(s^2+t^2)*((u-s)^2+(v-t)^2) := by
  have hx : 2*(u*t-v*s)*x=(u^2+v^2)*t-v*(s^2+t^2) := by
    linear_combination t*hu-v*hv
  have hy : 2*(u*t-v*s)*y=u*(s^2+t^2)-s*(u^2+v^2) := by
    linear_combination u*hv-s*hu
  calc
    4*(u*t-v*s)^2*(x^2+y^2) = (2*(u*t-v*s)*x)^2+(2*(u*t-v*s)*y)^2 := by ring
    _ = _ := by rw [hx,hy]; ring

/-- A numerically unresolved collinear triple cannot hide a bounded common
circle if its strictly positive product of squared side lengths exceeds the
certified upper bound on radius times squared chart determinant. -/
theorem circumradius (a b c x : Point) (equalB : dist2 x a=dist2 x b)
    (equalC : dist2 x a=dist2 x c) :
    4*(dist2 a b*dist2 a c*dist2 b c) = (det a b c)^2*dist2 x a := by
  let ux:=b.1-a.1
  let uy:=b.2-a.2
  let vx:=c.1-a.1
  let vy:=c.2-a.2
  let xx:=x.1-a.1
  let yy:=x.2-a.2
  have hu : 2*(ux*xx+uy*yy)=ux^2+uy^2 := by
    dsimp [ux,uy,xx,yy]
    unfold dist2 at equalB
    linear_combination equalB
  have hv : 2*(vx*xx+vy*yy)=vx^2+vy^2 := by
    dsimp [vx,vy,xx,yy]
    unfold dist2 at equalC
    linear_combination equalC
  have h:=translated_circum ux uy vx vy xx yy hu hv
  dsimp [ux,uy,vx,vy,xx,yy] at h
  unfold det A B dist2
  linear_combination -4*h

theorem unresolved_chart_impossible (a b c x : Point) (rad : ℝ)
    (atA : dist2 x a=rad) (atB : dist2 x b=rad) (atC : dist2 x c=rad)
    (separated : (det a b c)^2*rad < 4*(dist2 a b*dist2 a c*dist2 b c)) : False := by
  have eq:=circumradius a b c x (atA.trans atB.symm) (atA.trans atC.symm)
  rw [atA] at eq
  exact (not_lt_of_ge eq.le) separated

/-- A complete row of seven spoke labels determines an actual observer
uniquely as soon as the core contains a noncollinear triple. -/
theorem unique_observer (a b c x y : Point) (nz : det a b c≠0)
    (sa : dist2 x a=dist2 y a) (sb : dist2 x b=dist2 y b) (sc : dist2 x c=dist2 y c) : x=y := by
  obtain ⟨xx,xy⟩:=cramer a b c x nz
  obtain ⟨yx,yy⟩:=cramer a b c y nz
  apply Prod.ext
  · rw [xx,yx,sa,sb,sc]
  · rw [xy,yy,sa,sb,sc]

end Erdos132.ObserverCharts
#print axioms Erdos132.ObserverCharts.cramer
#print axioms Erdos132.ObserverCharts.circumradius
#print axioms Erdos132.ObserverCharts.unique_observer
