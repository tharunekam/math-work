import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import RightSemicircle

namespace Erdos132.HullIncidences

/-- In the lens centered at (-w,0),(w,0), the upper common contact (0,z)
is the unique maximizer of height.  This statement includes tangent disks. -/
theorem upper_contact {w z u v : ℝ} (hz : 0 ≤ z)
    (h1 : (u+w)^2+v^2 ≤ w^2+z^2) (h2 : (u-w)^2+v^2 ≤ w^2+z^2) :
    v ≤ z ∧ (v=z → u=0) := by
  have hs : u^2+v^2 ≤ z^2 := by nlinarith only [h1,h2]
  constructor
  · by_contra! bad
    have hp : 0 < (v-z)*(v+z) :=
      mul_pos (by linarith only [bad]) (by linarith only [bad,hz])
    nlinarith only [hp,hs,sq_nonneg u]
  · intro hv
    subst v
    have hzero : u*u=0 := by nlinarith only [hs,sq_nonneg u]
    rcases mul_eq_zero.mp hzero with e | e <;> exact e

/-- In a hull pin's open semicircle, an active disk contact cannot be the
middle of three sites at the same radius, if the two outer sites are in that
disk.  Coordinates are expressed in the pin's supporting frame. -/
theorem active_contact_not_middle {bx by₁ cx cy ex ey r2 px py d2 : ℝ}
    (b_circle : bx^2+by₁^2=r2) (c_circle : cx^2+cy^2=r2)
    (e_circle : ex^2+ey^2=r2) (cxpos : 0<cx) (pxpos : 0<px)
    (blo : by₁<cy) (ehi : cy<ey)
    (b_disk : (bx-px)^2+(by₁-py)^2 ≤ d2)
    (c_contact : (cx-px)^2+(cy-py)^2 = d2)
    (e_disk : (ex-px)^2+(ey-py)^2 ≤ d2) : False := by
  rcases Erdos132.DiameterEndpoints.middle_strict_distance b_circle c_circle e_circle
    cxpos blo ehi px py pxpos with h | h
  · linarith only [h,c_contact,b_disk]
  · linarith only [h,c_contact,e_disk]

/-- Convex-hull saturation with a unique diameter. Here n=h+i and the
second-distance multiplicity is t+c, with at most one contact per noncorner. -/
theorem unique_diameter_saturation {n h i t c : Nat} (hn : n=h+i) (hc : c≤i)
    (ht : t≤h+1) (abundant : n<t+c) :
    t=h+1 ∧ c=i ∧ t+c=n+1 := by omega

/-- Arithmetic consequence of the individual third-distance incidence bounds.
All quantities are natural numbers of vertices or unordered pairs. -/
theorem one_rare_hull_bound {n h a x u t m hh hc hu ii : Nat}
    (hull : h=a+x) (cover : a≤2*m)
    (first_second : m+2*t≤3*h) (second_by_block : t≤a+3*x)
    (uncovered : h+u+1≤t+a)
    (hull_edges : 3*hh≤3*a+10*x) (covered_edges : hc≤2*h)
    (uncovered_edges : hu≤h+u) (inner_edges : ii≤2*a+u)
    (third_frequent : n<hh+hc+hu+ii) :
    3*(n+2)<25*h := by
  by_cases split : 7*a≤6*h <;> omega

/-- Four corners with a unique diameter leave exactly five other pairs. -/
theorem unique_diameter_quadrilateral {n i t c : Nat} (hn : n=4+i)
    (hc : c≤i) (ht : t≤5) (abundant : n<t+c) :
    t=5 ∧ c=i := by omega

#print axioms upper_contact
#print axioms active_contact_not_middle
#print axioms unique_diameter_saturation
#print axioms one_rare_hull_bound
#print axioms unique_diameter_quadrilateral
end Erdos132.HullIncidences
