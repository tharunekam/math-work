import PlanarGram
import Mathlib.Tactic

namespace Erdos132.PolygonPalette
open Erdos132.PlanarGram

/-- Orthogonal projection onto the radius through x, without normalizing the radius. -/
noncomputable def radialProjection (y x z : Plane) : ℝ :=
  (x 0-y 0)*(z 0-y 0)+(x 1-y 1)*(z 1-y 1)

/-- Every other point of a closed disk projects strictly below a chosen boundary point. -/
theorem disk_exposes {x y z : Plane} (distinct : x≠z) (inside : sqDist y z≤sqDist y x) :
    radialProjection y x z<radialProjection y x x := by
  have positive := sqDist_pos distinct
  simp only [sqDist_coords] at positive inside
  dsimp [radialProjection]
  nlinarith only [positive,inside]

/-- The center of the witnessing disk need not be retained in the finite configuration. -/
theorem set_projection {S : Set Plane} {x y : Plane} (inside : ∀ z∈S, sqDist y z≤sqDist y x) :
    ∀ z∈S, z≠x → radialProjection y x z<radialProjection y x x := by
  intro z hz distinct
  exact disk_exposes distinct.symm (inside z hz)

/-- The Wronskian of two translated sine sequences has a fixed sign. -/
theorem sine_gap_identity (u v t : ℝ) :
    Real.sin (u+t)*Real.sin v-Real.sin u*Real.sin (v+t)=Real.sin t*Real.sin (v-u) := by
  rw [Real.sin_add,Real.sin_add,Real.sin_sub]
  ring

/-- Three successive equally spaced cosine samples determine their gap phase on (0,pi). -/
theorem sine_gap_order {u v t : ℝ} (hu : 0<u) (uv : u<v) (hv : v<Real.pi)
    (ht : 0<t) (ht' : t<Real.pi) :
    Real.sin u*Real.sin (v+t)<Real.sin (u+t)*Real.sin v := by
  have pos := mul_pos (Real.sin_pos_of_pos_of_lt_pi ht ht')
    (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr uv) (by linarith only [hu,hv] : v-u<Real.pi))
  linarith only [sine_gap_identity u v t,pos]

/-- Equal adjacent sine-gap ratios force exactly the same phase, without division. -/
theorem sine_gap_rigid {u v t : ℝ} (hu : 0<u) (hu' : u<Real.pi)
    (hv : 0<v) (hv' : v<Real.pi) (ht : 0<t) (ht' : t<Real.pi)
    (eq : Real.sin (u+t)*Real.sin v=Real.sin u*Real.sin (v+t)) : u=v := by
  rcases lt_trichotomy u v with less|equal|greater
  · exact False.elim ((sine_gap_order hu less hv' ht ht').ne eq.symm)
  · exact equal
  · have bad := sine_gap_order hv greater hu' ht ht'
    linarith only [bad,eq]

/-- Degree-three Chebyshev formulas give a positive defect in the first three gaps. -/
theorem first_gaps_strict {z : ℝ} (low : -1<z) (high : z<1) :
    (z-(2*z^2-1))^2 > (1-z)*((2*z^2-1)-(4*z^3-3*z)) := by
  have positive := mul_pos (sq_pos_of_pos (sub_pos.mpr high)) (show 0<1+z by linarith only [low])
  nlinarith only [positive]

/-- A multiplicatively shifted three-gap prefix has zero log-concavity defect. -/
theorem geometric_gaps {r a b c : ℝ} (h : b=r*a) (k : c=r*b) : b^2=a*c := by
  rw [k,h]
  ring

/-- A diameter-free convex core meeting the counting threshold has the whole old palette. -/
theorem palette_saturation {m q k : Nat} (convex : m/2≤k) (deleted : k+1≤q)
    (large : 2*(q-1)≤m) : k=m/2 ∧ q=k+1 := by omega

end Erdos132.PolygonPalette

#print axioms Erdos132.PolygonPalette.disk_exposes
#print axioms Erdos132.PolygonPalette.set_projection
#print axioms Erdos132.PolygonPalette.sine_gap_identity
#print axioms Erdos132.PolygonPalette.sine_gap_order
#print axioms Erdos132.PolygonPalette.sine_gap_rigid
#print axioms Erdos132.PolygonPalette.first_gaps_strict
#print axioms Erdos132.PolygonPalette.geometric_gaps
#print axioms Erdos132.PolygonPalette.palette_saturation
