import FleetHelpers.SquareRectangle
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FleetHelpers.SquareRectangleReal
open Filter
open scoped Topology

/-- The scalar charge for one strongly connected component whose four clusters
form the cyclic bipartite tournament. -/
def gap (t a b c d : ℝ) : ℝ :=
  3*(a*(max (t-b) 0)^2+b*(max (t-c) 0)^2+c*(max (t-d) 0)^2+d*(max (t-a) 0)^2)+
    6*a*b*d+(max (t-a-b-c-d) 0)^3-(max t 0)^3

private theorem castPos (z : ℤ) : (SquarePolar.pos z : ℝ)=max (z : ℝ) 0 := by
  by_cases h : 0≤z
  · have hz : (0 : ℝ)≤z := by exact_mod_cast h
    rw [max_eq_left hz]
    simp [SquarePolar.pos,h]
  · have hz : (z : ℝ)≤0 := by exact_mod_cast le_of_not_ge h
    rw [max_eq_right hz]
    simp [SquarePolar.pos,h]

theorem integral (t a b c d : ℕ) : 0≤gap t a b c d := by
  have bound := SquarePolar.rectangle (t : ℤ) a b c d (by positivity) (by positivity)
    (by positivity) (by positivity)
  have casted := Int.cast_le (R := ℝ) |>.mpr bound
  simp only [SquarePolar.cube,SquarePolar.sq,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_ofNat,castPos] at casted
  unfold gap
  nlinarith only [casted]

private theorem scale (u t a b c d : ℝ) (hu : 0≤u) :
    gap (u*t) (u*a) (u*b) (u*c) (u*d) = u^3*gap t a b c d := by
  have factor (x : ℝ) : max (u*x) 0 = u*max x 0 := by
    by_cases hx : 0≤x
    · rw [max_eq_left hx,max_eq_left (mul_nonneg hu hx)]
    · rw [max_eq_right (le_of_not_ge hx),max_eq_right (mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge hx)),mul_zero]
  unfold gap
  simp only [← mul_sub,factor]
  ring

/-- The integer certificate transfers to arbitrary nonnegative real masses by homogeneity
and coordinatewise approximation by rounded natural numbers. -/
theorem nonnegative (t a b c d : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d) :
    0≤gap t a b c d := by
  by_cases ht : 0≤t
  · let y (x u : ℝ) := (⌈x*u⌉₊ : ℝ)/u
    have cv (x : ℝ) (hx : 0≤x) : Tendsto (y x) atTop (𝓝 x) :=
      tendsto_nat_ceil_mul_div_atTop hx
    have cc : Continuous (fun v : ℝ × ℝ × ℝ × ℝ × ℝ => gap v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
      unfold gap
      fun_prop
    have cvall := (cv t ht).prodMk ((cv a ha).prodMk ((cv b hb).prodMk ((cv c hc).prodMk (cv d hd))))
    have cvall' : Tendsto (fun u : ℝ => (y t u, y a u, y b u, y c u, y d u))
        atTop (𝓝 (t, a, b, c, d)) := by
      simpa only [nhds_prod_eq] using cvall
    have cg : Tendsto (fun u : ℝ => gap (y t u) (y a u) (y b u) (y c u) (y d u))
        atTop (𝓝 (gap t a b c d)) :=
      (cc.continuousAt (x := (t, a, b, c, d))).tendsto.comp cvall'
    apply ge_of_tendsto cg
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    change 0≤gap (y t u) (y a u) (y b u) (y c u) (y d u)
    simp only [y, div_eq_inv_mul]
    rw [scale _ _ _ _ _ _ (inv_nonneg.mpr hu.le)]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hu.le) _) (integral _ _ _ _ _)
  · have hzero (x : ℝ) (hx : 0≤x) : max (t-x) 0 = 0 := max_eq_right (by linarith)
    rw [gap,max_eq_right (le_of_not_ge ht),hzero _ ha,hzero _ hb,hzero _ hc,hzero _ hd,
      max_eq_right (show t-a-b-c-d≤0 by linarith)]
    positivity

#print axioms nonnegative
end FleetHelpers.SquareRectangleReal
