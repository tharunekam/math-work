import Mathlib.Tactic

namespace Erdos132.SingletonDistanceField

/-- Two square roots with their squares and their nonzero difference in the same
real subfield both belong to that subfield. -/
theorem equal_height_products (F : Subfield ℝ) {u v : ℝ}
    (hu : u^2∈F) (hv : v^2∈F) (delta : u-v∈F) (outside : u∉F) : u=v := by
  by_contra ne
  have h0 : u-v≠0 := sub_ne_zero.mpr ne
  have sum : u+v∈F := by
    have h := F.div_mem (F.sub_mem hu hv) delta
    have e : (u^2-v^2)/(u-v)=u+v := by
      apply (div_eq_iff h0).mpr
      ring
    rwa [e] at h
  have both := F.add_mem sum delta
  have twice : u+v+(u-v)=2*u := by ring
  rw [twice] at both
  have two_mem : (2 : ℝ) ∈ F := by
    simpa only [one_add_one_eq_two] using F.add_mem F.one_mem F.one_mem
  have h := F.div_mem both two_mem
  have e : (2*u)/2=u := by ring
  exact outside (e ▸ h)

/-- If two horizontal sites are equidistant from both opposite sites on their
common line, their abscissas coincide. -/
theorem opposite_abscissas {a b x y : ℝ} (ne : a≠b)
    (hx : (x-a)^2=(x-b)^2) (hy : (y-a)^2=(y-b)^2) : x=y := by
  have ht : (a-b)*(x-y)=0 := by linear_combination (hy-hx)/2
  exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr ne))

/-- A horizontal line has at most two distinct abscissas at any prescribed
squared distance from a fixed site. -/
theorem third_abscissa {a b c x : ℝ} (different : a≠b)
    (hb : (a-x)^2=(b-x)^2) (hc : (a-x)^2=(c-x)^2) : c=a ∨ c=b := by
  have e : (a-b)*(a+b-2*x)=0 := by linear_combination hb
  have mid := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr different)
  have e' : (c-a)*(c-b)=0 := by linear_combination -hc+(a-c)*mid
  exact (mul_eq_zero.mp e').imp sub_eq_zero.mp sub_eq_zero.mp

/-- The order-six chord rotates the cube of the direction by a half-turn. -/
theorem chord_cube {z : ℂ} (chord : z^2-z+1=0) : z^3= -1 := by
  linear_combination (z+1)*chord

end Erdos132.SingletonDistanceField
#print axioms Erdos132.SingletonDistanceField.equal_height_products
#print axioms Erdos132.SingletonDistanceField.opposite_abscissas
#print axioms Erdos132.SingletonDistanceField.third_abscissa
#print axioms Erdos132.SingletonDistanceField.chord_cube
