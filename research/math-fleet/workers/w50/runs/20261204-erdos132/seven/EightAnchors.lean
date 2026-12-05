import RhombusGeometry
import CenteredTriangleCode

namespace Erdos132.Seven
open Erdos132.PlanarGram
open scoped Classical

/-- No four distinct codes of the unit rhombus can have all distances
bounded by the diameter. The two compatible triples are the two arms. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rhombus_no_four_codes :
    ∀ i j k l : Fin 6, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator i l≤48 → rhombusNumerator j k≤48 →
      rhombusNumerator j l≤48 → rhombusNumerator k l≤48 → False := by
  decide

/-- Unit rhombus with four further sites: exact code obstruction.
No multiplicity or finite-board hypothesis is needed. -/
theorem unit_rhombus_eight_impossible (o u v w : Plane) (p : Fin 4 → Plane)
    (pi : Function.Injective p) {y : ℝ} (hy : 3<y)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=1)
    (how : sqDist o w=1) (huw : sqDist u w=1) (hvw : sqDist v w=3)
    (codes : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=3 ∨ sqDist q (p i)=y)
    (diam : ∀ i j, i≠j → sqDist (p i) (p j)≤y) : False := by
  let U (z : Plane) := sqDist o z-sqDist u z+1
  let V (z : Plane) := sqDist w z-sqDist v z
  have metric (z t : Plane) : 3*(U z-U t)^2+(V z-V t)^2=12*sqDist z t :=
    rhombus_chart_metric o u v w z t hou hov huv how huw hvw
  have code (i : Fin 4) : y=4 ∧ ∃ j : Fin 6,
      U (p i)=(rhombusX j : ℝ) ∧ V (p i)=(rhombusY j : ℝ) := by
    have hm := rhombus_chart_moments o u v w (p i) hou hov huv how huw hvw
    obtain ⟨h4,ht⟩ := rhombus_code_table y _ _ _ _ hy
      (codes i o (by simp)) (codes i u (by simp))
      (codes i v (by simp)) (codes i w (by simp)) hm.1 hm.2
    exact ⟨h4,rhombus_code_chart _ _ _ _ ht⟩
  have hy4 := (code 0).1
  choose idx hx hv using fun i => (code i).2
  have ii : Function.Injective idx := by
    intro i j h
    have hU := (hx i).trans ((congrArg (fun n => (rhombusX n : ℝ)) h).trans (hx j).symm)
    have hV := (hv i).trans ((congrArg (fun n => (rhombusY n : ℝ)) h).trans (hv j).symm)
    have hm := metric (p i) (p j)
    rw [hU,hV] at hm
    have hz : sqDist (p i) (p j)=0 := by linarith
    exact pi (dist_eq_zero.mp ((sq_eq_zero_iff).mp hz))
  have bound (i j : Fin 4) (h : i≠j) : rhombusNumerator (idx i) (idx j)≤48 := by
    have hm := metric (p i) (p j)
    rw [hx i,hx j,hv i,hv j] at hm
    have hd := diam i j h
    rw [hy4] at hd
    have hle : (rhombusNumerator (idx i) (idx j) : ℝ)≤48 := by
      simp only [rhombusNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      linarith
    exact_mod_cast hle
  exact rhombus_no_four_codes _ _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
    (ii.ne (by decide)) (ii.ne (by decide)) (ii.ne (by decide)) (ii.ne (by decide))
    (bound 0 1 (by decide)) (bound 0 2 (by decide)) (bound 0 3 (by decide))
    (bound 1 2 (by decide)) (bound 1 3 (by decide)) (bound 2 3 (by decide))

/-- A two-length triangle with two equal sides of squared length a and
third side 3a determines every point by its three distances. -/
theorem centered_anchor_unique (o u v z t : Plane) {a : ℝ}
    (ha : 0<a) (hou : sqDist o u=a) (hov : sqDist o v=a) (huv : sqDist u v=3*a)
    (h0 : sqDist o z=sqDist o t) (h1 : sqDist u z=sqDist u t)
    (h2 : sqDist v z=sqDist v t) : z=t := by
  have h := pair_residual o u v z t
  rw [hou,hov,huv,h0,h1,h2] at h
  simp only [residual,ipCode,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
    zero_mul,sub_zero,zero_sub,neg_eq_zero] at h
  have hp : 0<4*a*a-(a+a-3*a)^2 := by nlinarith
  have hz : sqDist z t=0 := (mul_eq_zero.mp h).resolve_left hp.ne'
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hz)

end Erdos132.Seven
#print axioms Erdos132.Seven.rhombus_no_four_codes
#print axioms Erdos132.Seven.unit_rhombus_eight_impossible
#print axioms Erdos132.Seven.centered_anchor_unique
