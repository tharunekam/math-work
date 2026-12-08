import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos132.DiameterGap

/-- Squared-distance inequalities for an isolate in the three unit disks with
centres C=(0,c), U=(-1/2,0), V=(1/2,0). -/
structure StarIsolate (c x y : ℝ) : Prop where
  hub : x^2+(y-c)^2≤1
  left : (x+1/2)^2+y^2≤1
  right : (x-1/2)^2+y^2≤1

theorem star_height {D c : ℝ} (nonnegative : 0≤c) (diameter : 3≤D^2)
    (altitude : c^2=D^2-1/4) : 13/8<c := by
  by_contra! bound
  have comparison := (sq_le_sq₀ nonnegative (by norm_num : (0:ℝ)≤13/8)).mpr bound
  nlinarith only [comparison,altitude,diameter]

private theorem hub_lower {c x y : ℝ} (inside : StarIsolate c x y) : c-1≤y := by
  by_contra! low
  have large : (1:ℝ)<c-y := by linarith
  have comparison := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤1) (by linarith : 0≤c-y)).mpr large
  nlinarith only [comparison,inside.hub,sq_nonneg x]

private theorem far_disk {c x y : ℝ} (inside : StarIsolate c x y) :
    (|x|+1/2)^2+y^2≤1 := by
  rcases le_total 0 x with positive|negative
  · rw [abs_of_nonneg positive]
    exact inside.left
  · rw [abs_of_nonpos negative]
    nlinarith only [inside.right]

theorem star_isolate_box {c x y : ℝ} (high : 13/8<c) (inside : StarIsolate c x y) :
    |x|<9/32 ∧ 5/8<y ∧ y<7/8 := by
  have lower : 5/8<y := by linarith [hub_lower inside]
  have upper : y<7/8 := by
    by_contra! large
    have cmp := (sq_le_sq₀ (by norm_num : (0:ℝ)≤7/8) (by linarith : 0≤y)).mpr large
    nlinarith only [cmp,inside.left,inside.right,sq_nonneg x]
  refine ⟨?_,lower,upper⟩
  by_contra! wide
  have cmp := (sq_le_sq₀ (by norm_num : (0:ℝ)≤25/32)
    (by positivity : 0≤|x|+1/2)).mpr (show 25/32≤|x|+1/2 by linarith)
  have vertical := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤5/8) (by linarith : 0≤y)).mpr lower
  nlinarith only [cmp,vertical,far_disk inside]

/-- The strict half-plane inequalities of the three sides of the hub triangle. -/
theorem star_isolate_in_triangle {c x y : ℝ} (high : 13/8<c) (altitude : 11/4≤c^2)
    (inside : StarIsolate c x y) : 0<y ∧ 2*c*|x|<c-y := by
  obtain ⟨_,lo,hi⟩ := star_isolate_box high inside
  have cy : 0<c := by linarith
  have py : 0<y := by linarith
  have gap : 4*c<12*y := by linarith [hub_lower inside]
  have extra := mul_nonneg (show 0≤4*c^2+1-12 by linarith) py.le
  have weighted : 0<(4*c^2+1)*y-4*c := by nlinarith only [gap,extra]
  have strict : 4*c^2*(1-y^2)<(2*c-y)^2 := by nlinarith only [mul_pos py weighted]
  have disk := mul_le_mul_of_nonneg_left
    (show (|x|+1/2)^2≤1-y^2 by linarith [far_disk inside])
    (show 0≤4*c^2 by positivity)
  have squares : (2*c*(|x|+1/2))^2<(2*c-y)^2 := by nlinarith only [disk,strict]
  have linear := (sq_lt_sq₀ (by positivity : 0≤2*c*(|x|+1/2))
    (by linarith : 0≤2*c-y)).mp squares
  exact ⟨py,by nlinarith only [linear]⟩

/-- Any two isolates have squared distance less than (5/8)^2. -/
theorem star_isolate_separation {c x y z w : ℝ} (high : 13/8<c)
    (p : StarIsolate c x y) (q : StarIsolate c z w) : (x-z)^2+(y-w)^2<(5/8:ℝ)^2 := by
  obtain ⟨bx,by0,by1⟩ := star_isolate_box high p
  obtain ⟨bz,bw0,bw1⟩ := star_isolate_box high q
  obtain ⟨xl,xr⟩ := abs_lt.mp bx
  obtain ⟨zl,zr⟩ := abs_lt.mp bz
  have dx : |x-z|<9/16 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have dy : |y-w|<1/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have sx := (sq_lt_sq₀ (abs_nonneg (x-z)) (by norm_num : (0:ℝ)≤9/16)).mpr dx
  have sy := (sq_lt_sq₀ (abs_nonneg (y-w)) (by norm_num : (0:ℝ)≤1/4)).mpr dy
  rw [sq_abs] at sx sy
  nlinarith only [sx,sy]

/-- Distances from each isolate to all three hubs exceed every inter-isolate distance. -/
theorem star_hub_separation {c x y : ℝ} (high : 13/8<c) (p : StarIsolate c x y) :
    (5/8:ℝ)^2<x^2+(y-c)^2 ∧ (5/8:ℝ)^2<(x+1/2)^2+y^2 ∧
      (5/8:ℝ)^2<(x-1/2)^2+y^2 := by
  obtain ⟨_,lo,hi⟩ := star_isolate_box high p
  have sy := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤5/8) (by linarith : 0≤y)).mpr lo
  have vertical : (5/8:ℝ)<c-y := by linarith
  have sc := (sq_lt_sq₀ (by norm_num : (0:ℝ)≤5/8) (by linarith : 0≤c-y)).mpr vertical
  exact ⟨by nlinarith only [sc,sq_nonneg x],
    by nlinarith only [sy,sq_nonneg (x+1/2)],by nlinarith only [sy,sq_nonneg (x-1/2)]⟩

/-- A diameter graph induced four-vertex path imposes d²+dD≥D². The
coordinates are normalized so the central diameter edge is from (0,0) to (1,0). -/
theorem induced_path_golden_bound {u v x y r : ℝ} (nonnegative : 0≤r)
    (first : u^2+v^2=1) (last : (x-1)^2+y^2=1)
    (shortA : (u-1)^2+v^2≤r^2) (shortB : x^2+y^2≤r^2)
    (shortEnds : (u-x)^2+(v-y)^2≤r^2) : 1≤r^2+r := by
  have ux : u-x≤r := by
    by_contra! longer
    have squared := (sq_lt_sq₀ nonnegative (nonnegative.trans longer.le)).mpr longer
    nlinarith only [squared,shortEnds,sq_nonneg (v-y)]
  nlinarith only [first,last,shortA,shortB,ux]

end Erdos132.DiameterGap
#print axioms Erdos132.DiameterGap.star_height
#print axioms Erdos132.DiameterGap.star_isolate_box
#print axioms Erdos132.DiameterGap.star_isolate_in_triangle
#print axioms Erdos132.DiameterGap.star_isolate_separation
#print axioms Erdos132.DiameterGap.star_hub_separation
#print axioms Erdos132.DiameterGap.induced_path_golden_bound
