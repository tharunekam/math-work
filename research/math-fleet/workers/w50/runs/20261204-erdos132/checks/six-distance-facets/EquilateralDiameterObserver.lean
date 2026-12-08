import PhysicalObserverCharts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos132.ObserverCharts

theorem area_from_edges (a b c : Point) :
    (det a b c)^2 = 4*(4*dist2 a b*dist2 a c - (dist2 a b+dist2 a c-dist2 b c)^2) := by
  unfold det A B dist2
  ring

/-- The squared circumradius of an equilateral triangle is one third of
its squared side. This excludes three diameter spokes to an equilateral
base independently of any angular or degree assumptions. -/
theorem equilateral_common_radius (a b c p : Point) (S R : ℝ) (pos : 0<S)
    (ab : dist2 a b=S) (ac : dist2 a c=S) (bc : dist2 b c=S)
    (pa : dist2 p a=R) (pb : dist2 p b=R) (pc : dist2 p c=R) : 3*R=S := by
  have area:=area_from_edges a b c
  rw [ab,ac,bc] at area
  have exactArea : (det a b c)^2=12*S^2 := by linear_combination area
  have eq:=circumradius a b c p (pa.trans pb.symm) (pa.trans pc.symm)
  rw [ab,ac,bc,pa,exactArea] at eq
  have factor : (4*S^2)*(3*R-S)=0 := by linear_combination -eq
  have nz : (4:ℝ)*S^2≠0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left nz)

theorem no_three_equilateral_diameter_spokes (a b c p : Point) (S R : ℝ) (pos : 0<S)
    (maximum : S≤R) (ab : dist2 a b=S) (ac : dist2 a c=S) (bc : dist2 b c=S)
    (pa : dist2 p a=R) (pb : dist2 p b=R) (pc : dist2 p c=R) : False := by
  have eq:=equilateral_common_radius a b c p S R pos ab ac bc pa pb pc
  linarith only [eq,pos,maximum]

end Erdos132.ObserverCharts
#print axioms Erdos132.ObserverCharts.no_three_equilateral_diameter_spokes
