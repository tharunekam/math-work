import Mathlib

namespace Erdos132.SplitCircle

variable {K : Type*} [Field K]

/-- Squared distance in split coordinates from p to the unit site (u,u⁻¹). -/
def square (p : K × K) (u : K) : K := (p.1-u)*(p.2-u⁻¹)

/-- Determinant of the two difference equations based at u. -/
def det (u v w : K) : K :=
  (u⁻¹-v⁻¹)*(u-w) - (u⁻¹-w⁻¹)*(u-v)

theorem det_factor {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    det u v w = (v-u)*(w-u)*(v-w)/(u*v*w) := by
  unfold det
  field_simp [hu,hv,hw] <;> ring

theorem det_ne {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvu : v ≠ u) (hwu : w ≠ u) (hvw : v ≠ w) : det u v w ≠ 0 := by
  rw [det_factor hu hv hw]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hvu) (sub_ne_zero.mpr hwu))
      (sub_ne_zero.mpr hvw)) (mul_ne_zero (mul_ne_zero hu hv) hw)

theorem difference (p : K × K) {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    square p v - square p u = (u⁻¹-v⁻¹)*p.1+(u-v)*p.2 := by
  unfold square
  field_simp [hu,hv] <;> ring

/-- Both coordinates are explicit regular rational functions of three measured
values wherever the three unit anchors remain distinct and nonzero. -/
theorem recover (p : K × K) {u v w : K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvu : v ≠ u) (hwu : w ≠ u) (hvw : v ≠ w) :
    p.1 = ((square p v-square p u)*(u-w)-(square p w-square p u)*(u-v))/det u v w ∧
    p.2 = ((u⁻¹-v⁻¹)*(square p w-square p u)-(u⁻¹-w⁻¹)*(square p v-square p u))/det u v w := by
  have hd := det_ne hu hv hw hvu hwu hvw
  constructor
  · apply (eq_div_iff hd).2
    rw [difference p hu hv,difference p hu hw]
    unfold det
    ring
  · apply (eq_div_iff hd).2
    rw [difference p hu hv,difference p hu hw]
    unfold det
    ring

theorem three_sites_determine {p q : K × K} {u v w : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvu : v ≠ u) (hwu : w ≠ u) (hvw : v ≠ w)
    (eu : square p u = square q u) (ev : square p v = square q v)
    (ew : square p w = square q w) : p=q := by
  obtain ⟨px,py⟩ := recover p hu hv hw hvu hwu hvw
  obtain ⟨qx,qy⟩ := recover q hu hv hw hvu hwu hvw
  rw [eu,ev,ew] at px py
  exact Prod.ext (px.trans qx.symm) (py.trans qy.symm)

/-- The two possibilities at a single anchor on the unit conic are the
original site and its reflection about the pin's axis. -/
theorem equal_unit_chords {u x y : K} (hu : u ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (same : square (x,x⁻¹) u = square (y,y⁻¹) u) : x=y ∨ x*y=u^2 := by
  have law (z : K) (hz : z ≠ 0) :
      u*z*square (z,z⁻¹) u = 2*u*z-z^2-u^2 := by
    change u*z*((z-u)*(z⁻¹-u⁻¹)) = 2*u*z-z^2-u^2
    field_simp [hu,hz] <;> ring
  have eq : (u*x*square (x,x⁻¹) u)*y = (u*y*square (y,y⁻¹) u)*x := by
    rw [same]
    ring
  rw [law x hx,law y hy] at eq
  have fact : (x-y)*(x*y-u^2)=0 := by linear_combination -eq
  exact (mul_eq_zero.mp fact).imp sub_eq_zero.mp sub_eq_zero.mp

#print axioms Erdos132.SplitCircle.det_factor
#print axioms Erdos132.SplitCircle.recover
#print axioms Erdos132.SplitCircle.three_sites_determine
#print axioms Erdos132.SplitCircle.equal_unit_chords
end Erdos132.SplitCircle
