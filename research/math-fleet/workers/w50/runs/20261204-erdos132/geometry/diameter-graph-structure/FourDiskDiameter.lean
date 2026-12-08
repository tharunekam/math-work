import PlanarGram
import Mathlib.Tactic

namespace Erdos132.FourDisks
open Erdos132.PlanarGram

noncomputable def halfSq (a b : Plane) : ℝ := sqDist a b / 4

noncomputable def halfDot (a b c d : Plane) : ℝ :=
  ((a 0-b 0)*(c 0-d 0)+(a 1-b 1)*(c 1-d 1))/4

/-- Averaging opposite cross squares centers the two segments. -/
theorem centered_bound (a b c d : Plane) (ac : sqDist a c≤1) (ad : sqDist a d≤1)
    (bc : sqDist b c≤1) (bd : sqDist b d≤1) :
    |2*halfDot a b c d| ≤ 1-halfSq a b-halfSq c d := by
  rw [abs_le]
  simp only [halfDot,halfSq,sqDist_coords] at *
  have ox := sq_nonneg (a 0+b 0-c 0-d 0)
  have oy := sq_nonneg (a 1+b 1-c 1-d 1)
  constructor <;> nlinarith only [ac,ad,bc,bd,ox,oy]

/-- Three segment half-vectors have zero Gram determinant in the Euclidean plane. -/
theorem segment_gram (a b c d x y : Plane) :
    halfSq a b*halfSq c d*halfSq x y+2*halfDot a b c d*halfDot a b x y*halfDot c d x y
      -halfSq a b*(halfDot c d x y)^2-halfSq c d*(halfDot a b x y)^2
      -halfSq x y*(halfDot a b c d)^2=0 := by
  simp only [halfSq,halfDot,sqDist_coords]
  ring

private theorem linear_of_square {a b : ℝ} (hb : 0≤b) (squares : a^2≤b^2) : a≤b := by
  by_contra! larger
  have positive : 0<a+b := by linarith only [larger,hb]
  nlinarith only [squares,mul_pos (sub_pos.mpr larger) positive]

private theorem abs_double (x : ℝ) : |2*x|=2*|x| := by
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

/-- Eliminate the three scalar products of a planar Gram matrix with equal first radii. -/
theorem gram_bound {r s a c u v : ℝ} (hr : 0<r)
    (scale : a^2=4*r-1) (hc : |2*c|≤1-2*r)
    (hu : |2*u|≤1-r-s^2) (hv : |2*v|≤1-r-s^2)
    (gram : r*r*s^2 + 2*c*u*v-r*v^2-r*u^2-s^2*c^2=0) : (2*s+a)^2≤3 := by
  rw [abs_double] at hc hu hv
  let B := (1-r-s^2)/2
  have bu : |u|≤B := by dsimp [B]; linarith only [hu]
  have bv : |v|≤B := by dsimp [B]; linarith only [hv]
  have bpos : 0≤B := (abs_nonneg u).trans bu
  have rpositive : 0<r+|c| := add_pos_of_pos_of_nonneg hr (abs_nonneg c)
  have squ {z : ℝ} (bz : |z|≤B) : z^2≤B^2 := by
    have h := mul_le_mul bz bz (abs_nonneg z) bpos
    nlinarith only [h,sq_abs z]
  have both := mul_le_mul bu bv (abs_nonneg v) bpos
  have signed : -(c*(u*v)) ≤ |c|*(|u|*|v|) := by
    simpa only [abs_mul] using neg_le_abs (c*(u*v))
  have absProd := mul_le_mul_of_nonneg_left both (abs_nonneg c)
  have ru := mul_le_mul_of_nonneg_left (squ bu) hr.le
  have rv := mul_le_mul_of_nonneg_left (squ bv) hr.le
  have clear : (r-|c|)*s^2 ≤ 2*B^2 := by
    by_contra! bad
    have pos := mul_pos rpositive (sub_pos.mpr bad)
    have eq := congrArg (fun t : ℝ => t*s^2) (sq_abs c)
    nlinarith only [gram,pos,ru,rv,signed,absProd,eq]
  have coeff : a^2 ≤ 2*(r-|c|) := by linarith only [scale,hc]
  have coefProd := mul_le_mul_of_nonneg_right coeff (sq_nonneg s)
  have lin : a*s≤2*B := linear_of_square (by linarith only [bpos]) (by
    nlinarith only [clear,coefProd])
  dsimp [B] at lin
  nlinarith only [lin,scale]

/-- Sharp common-unit-disk diameter for two disjoint equal-diameter edges. -/
theorem four_disk_diameter {D : ℝ} (hD : 1<D) (a b c d x y : Plane)
    (ab : sqDist a b=D^2) (cd : sqDist c d=D^2)
    (ac : sqDist a c≤1) (ad : sqDist a d≤1) (bc : sqDist b c≤1) (bd : sqDist b d≤1)
    (ax : sqDist a x≤1) (ay : sqDist a y≤1) (bx : sqDist b x≤1) (byEdge : sqDist b y≤1)
    (cx : sqDist c x≤1) (cy : sqDist c y≤1) (dx : sqDist d x≤1) (dy : sqDist d y≤1) :
    dist x y ≤ Real.sqrt 3 - Real.sqrt (D^2-1) := by
  let r := D^2/4
  let s := dist x y/2
  have hb : halfSq a b=r := by simp only [halfSq,ab,r]
  have hd : halfSq c d=r := by simp only [halfSq,cd,r]
  have hz : halfSq x y=s^2 := by simp only [halfSq,sqDist,s]; ring
  have h0 := centered_bound a b c d ac ad bc bd
  have h1 := centered_bound a b x y ax ay bx byEdge
  have h2 := centered_bound c d x y cx cy dx dy
  have hg := segment_gram a b c d x y
  rw [hb,hd] at h0
  rw [hb,hz] at h1
  rw [hd,hz] at h2
  rw [hb,hd,hz] at hg
  have nonneg : 0≤D^2-1 := by nlinarith only [hD,sq_nonneg (D-1)]
  have scale : (Real.sqrt (D^2-1))^2=4*r-1 := by
    rw [Real.sq_sqrt nonneg]
    dsimp [r]
    ring
  have hr : 0<r := div_pos (sq_pos_of_pos (by linarith only [hD] : 0<D)) (by norm_num)
  have bound := gram_bound hr scale
    (show |2*halfDot a b c d|≤1-2*r by linarith only [h0]) h1 h2 hg
  have num : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have smaller := linear_of_square (Real.sqrt_nonneg 3)
    (show (2*s+Real.sqrt (D^2-1))^2≤(Real.sqrt 3)^2 by rw [num]; exact bound)
  dsimp [s] at smaller
  linarith only [smaller]

end Erdos132.FourDisks

#print axioms Erdos132.FourDisks.centered_bound
#print axioms Erdos132.FourDisks.segment_gram
#print axioms Erdos132.FourDisks.gram_bound
#print axioms Erdos132.FourDisks.four_disk_diameter
