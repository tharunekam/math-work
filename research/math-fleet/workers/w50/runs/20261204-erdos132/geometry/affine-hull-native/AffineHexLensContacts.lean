import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos132.AffineHull

/-- Both circle equations about a pair of horizontal centers force their common
point onto the perpendicular bisector, and determine its transverse square. -/
theorem horizontal_circle_junction {a r x y : ℝ} (ha : a ≠ 0)
    (left : (x+a)^2+y^2=r^2) (right : (x-a)^2+y^2=r^2) :
    x=0 ∧ y^2=r^2-a^2 := by
  have product : x*a=0 := by nlinarith [left,right]
  have hx := (mul_eq_zero.mp product).resolve_right ha
  exact ⟨hx,by rw [hx] at left; nlinarith⟩

/-- The two junctions of a closed symmetric lens are its unique transverse
support points. Adding sites on the line of centers preserves this property. -/
theorem lens_junction_support {a r h x y : ℝ} (hh : 0 < h) (height : a^2+h^2=r^2)
    (site : ((x+a)^2+y^2≤r^2 ∧ (x-a)^2+y^2≤r^2) ∨ y=0) :
    |y|≤h ∧ (|y|=h → x=0) := by
  rcases site with ⟨left,right⟩ | hy
  · have radial : x^2+y^2≤h^2 := by nlinarith [left,right,height]
    have vertical : |y|^2 ≤ h^2 := by rw [sq_abs]; nlinarith [sq_nonneg x]
    refine ⟨(sq_le_sq₀ (abs_nonneg y) hh.le).mp vertical,?_⟩
    intro saturated
    have same : y^2=h^2 := by rw [←saturated,sq_abs]
    have zero : x*x=0 := by nlinarith [sq_nonneg x]
    exact (mul_eq_zero.mp zero).elim id id
  · subst y
    rw [abs_zero]
    exact ⟨hh.le,fun equal => False.elim (hh.ne equal)⟩

/-- When the short antipode has length d, every point of the hexagon has
ordinate between -d/2 and d/2. A horizontal pair of active centers cannot have
a common d-neighbor in that strip. -/
theorem hex_horizontal_impossible {d row x y : ℝ} (hd : 0 < d)
    (hrow : row=d/4 ∨ row= -(d/4)) (low : -(d/2) ≤ y) (high : y ≤ d/2)
    (left : (x+d/2)^2+(y-row)^2=d^2) (right : (x-d/2)^2+(y-row)^2=d^2) : False := by
  have half : d/2 ≠ 0 := ne_of_gt (by linarith)
  have h := (horizontal_circle_junction half left right).2
  have lo : 0 ≤ 3*d/4+(y-row) := by rcases hrow with hr | hr <;> linarith
  have hi : 0 ≤ 3*d/4-(y-row) := by rcases hrow with hr | hr <;> linarith
  nlinarith [mul_nonneg lo hi,sq_pos_of_pos hd]

/-- A nondegenerate vertical pair has at most one common circle junction
in either one of the closed half-planes bounded by the line of its centers. -/
theorem vertical_contacts_unique {a b r x y x' y' : ℝ} (hb : b ≠ 0)
    (l : (x-a)^2+(y-b)^2=r^2) (u : (x-a)^2+(y+b)^2=r^2)
    (l' : (x'-a)^2+(y'-b)^2=r^2) (u' : (x'-a)^2+(y'+b)^2=r^2)
    (side : (x ≤ a ∧ x' ≤ a) ∨ (a ≤ x ∧ a ≤ x')) : x=x' ∧ y=y' := by
  have yb : y*b = 0 := by nlinarith [l,u]
  have yb' : y'*b = 0 := by nlinarith [l',u']
  have yz := (mul_eq_zero.mp yb).resolve_right hb
  have yz' := (mul_eq_zero.mp yb').resolve_right hb
  have same : (x-a)^2 = (x'-a)^2 := by rw [yz] at l; rw [yz'] at l'; nlinarith
  refine ⟨?_,yz.trans yz'.symm⟩
  rcases side with ⟨xl,xl'⟩ | ⟨xr,xr'⟩
  · have absval := (sq_eq_sq_iff_abs_eq_abs _ _).mp same
    rw [abs_of_nonpos (sub_nonpos.mpr xl),abs_of_nonpos (sub_nonpos.mpr xl')] at absval
    linarith
  · have absval := (sq_eq_sq_iff_abs_eq_abs _ _).mp same
    rw [abs_of_nonneg (sub_nonneg.mpr xr),abs_of_nonneg (sub_nonneg.mpr xr')] at absval
    linarith

/-- The antipodal junction height is positive in the specific tied hexagon.
Its active centers have coordinates of magnitudes d/2 and d/4. -/
theorem hex_antipodal_height {d h a : ℝ} (hd : 0 < d) (hh : 0 ≤ h)
    (radius : a^2=(d/2)^2+(d/4)^2) (boundary : a^2+h^2=d^2) : 0 < h := by
  by_contra! bad
  have zero : h=0 := le_antisymm bad hh
  rw [zero] at boundary
  nlinarith [sq_pos_of_pos hd]

end Erdos132.AffineHull
#print axioms Erdos132.AffineHull.horizontal_circle_junction
#print axioms Erdos132.AffineHull.lens_junction_support
#print axioms Erdos132.AffineHull.hex_horizontal_impossible
#print axioms Erdos132.AffineHull.vertical_contacts_unique
#print axioms Erdos132.AffineHull.hex_antipodal_height
