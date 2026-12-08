import FourDiskDiameter
import Mathlib.Tactic

namespace Erdos132.FourDisks
open Erdos132.PlanarGram

noncomputable def midpointGap (a b x y : Plane) : ℝ :=
  ((a 0+b 0-x 0-y 0)^2+(a 1+b 1-x 1-y 1)^2)/4

/-- Keep the midpoint-displacement term when averaging opposite cross squares. -/
theorem centered_with_offset (a b x y : Plane) (ax : sqDist a x≤1) (ay : sqDist a y≤1)
    (bx : sqDist b x≤1) (byEdge : sqDist b y≤1) :
    |2*halfDot a b x y|≤1-halfSq a b-halfSq x y-midpointGap a b x y := by
  rw [abs_le]
  simp only [halfDot,halfSq,sqDist_coords,midpointGap] at *
  constructor <;> nlinarith only [ax,ay,bx,byEdge]

private theorem norm_of_square {u B : ℝ} (bpos : 0≤B) (equal : B^2-u^2=0) : |u|=B := by
  have h : (B-|u|)*(B+|u|)=0 := by nlinarith only [equal,sq_abs u]
  rcases mul_eq_zero.mp h with h|h
  · linarith only [h]
  · linarith only [h,bpos,abs_nonneg u]

private theorem twice_abs (u : ℝ) : |2*u|=2*|u| := by
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]

/-- Equality in the compressed Gram bound forces both other centered constraints to saturate. -/
theorem gram_tight {r s a c u v : ℝ} (hr : 0<r) (scale : a^2=4*r-1)
    (hc : |2*c|≤1-2*r) (hu : |2*u|≤1-r-s^2) (hv : |2*v|≤1-r-s^2)
    (gram : r*r*s^2+2*c*u*v-r*v^2-r*u^2-s^2*c^2=0) (sharp : (2*s+a)^2=3) :
    |2*u|=1-r-s^2 ∧ |2*v|=1-r-s^2 := by
  rw [twice_abs] at hc hu hv
  let B := (1-r-s^2)/2
  have bu : |u|≤B := by dsimp [B]; linarith only [hu]
  have bv : |v|≤B := by dsimp [B]; linarith only [hv]
  have bpos := (abs_nonneg u).trans bu
  have sqDefect {z : ℝ} (bz : |z|≤B) : 0≤r*(B^2-z^2) := by
    have h := mul_le_mul bz bz (abs_nonneg z) bpos
    apply mul_nonneg hr.le
    nlinarith only [h,sq_abs z]
  have su := sqDefect bu
  have sv := sqDefect bv
  have both := mul_le_mul bu bv (abs_nonneg v) bpos
  have bound := mul_le_mul_of_nonneg_left both (abs_nonneg c)
  have signed : -(c*(u*v))≤|c|*(|u|*|v|) := by
    simpa only [abs_mul] using neg_le_abs (c*(u*v))
  have csq := congrArg (fun t : ℝ => t*s^2) (sq_abs c)
  have defects : r*(B^2-u^2)+r*(B^2-v^2)≤(r+|c|)*(2*B^2-(r-|c|)*s^2) := by
    nlinarith only [gram,bound,signed,csq]
  have tight : a*s=2*B := by dsimp [B]; nlinarith only [sharp,scale]
  have squared := congrArg (fun t : ℝ => t^2) tight
  have coeff : a^2≤2*(r-|c|) := by linarith only [scale,hc]
  have mulCoeff := mul_le_mul_of_nonneg_right coeff (sq_nonneg s)
  have residual : 2*B^2-(r-|c|)*s^2≤0 := by nlinarith only [squared,mulCoeff]
  have all := mul_nonpos_of_nonneg_of_nonpos (add_nonneg hr.le (abs_nonneg c)) residual
  have u0 : r*(B^2-u^2)=0 := by linarith only [su,sv,all,defects]
  have v0 : r*(B^2-v^2)=0 := by linarith only [su,sv,all,defects]
  have uEq := norm_of_square bpos ((mul_eq_zero.mp u0).resolve_left hr.ne')
  have vEq := norm_of_square bpos ((mul_eq_zero.mp v0).resolve_left hr.ne')
  simp only [twice_abs,uEq,vEq]
  dsimp [B]
  constructor <;> ring

/-- Coordinate sums encode equality of physical midpoints without divisions. -/
def SameMidpoint (a b x y : Plane) : Prop :=
  a 0+b 0=x 0+y 0 ∧ a 1+b 1=x 1+y 1

private theorem midpoint_of_tight {a b x y : Plane}
    (offset : |2*halfDot a b x y|≤1-halfSq a b-halfSq x y-midpointGap a b x y)
    (tight : |2*halfDot a b x y|=1-halfSq a b-halfSq x y) : SameMidpoint a b x y := by
  have nonpos : midpointGap a b x y≤0 := by linarith only [offset,tight]
  dsimp [midpointGap] at nonpos
  have xx := sq_nonneg (a 0+b 0-x 0-y 0)
  have yy := sq_nonneg (a 1+b 1-x 1-y 1)
  have zero (z : ℝ) (h : z^2=0) : z=0 := by
    rw [pow_two] at h
    exact (mul_eq_zero.mp h).elim id id
  have fx := zero _ (show (a 0+b 0-x 0-y 0)^2=0 by linarith only [nonpos,xx,yy])
  have fy := zero _ (show (a 1+b 1-x 1-y 1)^2=0 by linarith only [nonpos,xx,yy])
  exact ⟨by linarith only [fx],by linarith only [fy]⟩

/-- A sharp common-disk segment and both diameter segments have a single actual midpoint. -/
theorem sharp_midpoints {D : ℝ} (hD : 1<D) (a b c d x y : Plane)
    (ab : sqDist a b=D^2) (cd : sqDist c d=D^2)
    (ac : sqDist a c≤1) (ad : sqDist a d≤1) (bc : sqDist b c≤1) (bd : sqDist b d≤1)
    (ax : sqDist a x≤1) (ay : sqDist a y≤1) (bx : sqDist b x≤1) (byEdge : sqDist b y≤1)
    (cx : sqDist c x≤1) (cy : sqDist c y≤1) (dx : sqDist d x≤1) (dy : sqDist d y≤1)
    (sharp : dist x y+Real.sqrt (D^2-1)=Real.sqrt 3) :
    SameMidpoint a b x y ∧ SameMidpoint c d x y := by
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
  have saturated : (2*s+Real.sqrt (D^2-1))^2=3 := by
    have eq := congrArg (fun t : ℝ => t^2) sharp
    have two : 2*s=dist x y := by dsimp [s]; ring
    rw [two]
    simpa only [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)] using eq
  have pair := gram_tight hr scale (show |2*halfDot a b c d|≤1-2*r by linarith only [h0])
    h1 h2 hg saturated
  constructor
  · apply midpoint_of_tight (centered_with_offset a b x y ax ay bx byEdge)
    simpa only [hb,hz] using pair.1
  · apply midpoint_of_tight (centered_with_offset c d x y cx cy dx dy)
    simpa only [hd,hz] using pair.2

end Erdos132.FourDisks

#print axioms Erdos132.FourDisks.centered_with_offset
#print axioms Erdos132.FourDisks.gram_tight
#print axioms Erdos132.FourDisks.sharp_midpoints
