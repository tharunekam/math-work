import PlanarGram
import Mathlib.Tactic

namespace Erdos132.DiameterPathGeometry
open Erdos132.PlanarGram

/-- The four disk strips put every two of their common sites at subunit distance. -/
theorem strip_distance_lt_one {p q : Plane} {v w k : ℝ}
    (hv : 0≤v) (vw : v<293/1000) (ww : w<293/1000)
    (kx : 433/500 ≤ k) (ks : k^2=1-(1/2-w)^2)
    (left : -(v+w)≤p 0-q 0) (right : p 0-q 0≤v+w)
    (high : 0≤p 1-q 1) (low : p 1-q 1≤k-7/250-v) :
    sqDist p q < 1 := by
  have xfac := mul_nonneg (show 0≤v+w+(p 0-q 0) by linarith only [left])
    (sub_nonneg.mpr right)
  have yfac := mul_nonneg (sub_nonneg.mpr low)
    (show 0≤(k-7/250-v)+(p 1-q 1) by linarith only [low,high])
  have reduce := mul_nonneg hv (show 0≤k-7/250-v-w by linarith only [vw,ww,kx])
  rw [sqDist_coords]
  nlinarith only [xfac,yfac,reduce,ks,kx,ww]

/-- The larger circle ordinate is above the perpendicular bisector line at 1/2
whenever a diameter pentagon has ratio below the golden threshold. -/
theorem cycle_midpoint_square {D R H y : ℝ} (radius : D=2*R)
    (disk : H^2=1-R^2) (arc : y^2=D^2-(R+1/2)^2)
    (larger : 1<D) (below : D^2<D+1) :
    (R+R^2-H^2)^2 < (2*H*y)^2 := by
  have factor : (2*H*y)^2-(R+R^2-H^2)^2=(D+1-D^2)*(D^2+D-2) := by
    calc (2*H*y)^2-(R+R^2-H^2)^2 = 4*H^2*y^2-(R+R^2-H^2)^2 := by ring
         _ = (D+1-D^2)*(D^2+D-2) := by rw [disk,arc,radius]; ring
  have pos : 0<D^2+D-2 := by
    have h := mul_pos (sub_pos.mpr larger) (show 0<D+2 by linarith only [larger])
    nlinarith only [h]
  have product := mul_pos (sub_pos.mpr below) pos
  linarith only [factor,product]

theorem cycle_midpoint_above {D R H y : ℝ} (radius : D=2*R)
    (disk : H^2=1-R^2) (arc : y^2=D^2-(R+1/2)^2)
    (larger : 1<D) (below : D^2<D+1) (hp : 0<H) (yp : 0<y) :
    R+R^2-H^2 < 2*H*y := by
  have gap := cycle_midpoint_square radius disk arc larger below
  have pos : 0<2*H*y := by positivity
  by_contra! bad
  have product := mul_nonneg (sub_nonneg.mpr bad)
    (show 0≤(R+R^2-H^2)+2*H*y by linarith only [bad,pos])
  nlinarith only [gap,product]

/-- The cosine rule for leaves at different triangle corners forces
the sum of their two angles to exceed sixty degrees. Here a and b
are the cosines of their half-sum and half-difference. -/
theorem triangle_leaf_pair_gap {D a b : ℝ} (ratio : 2≤D^2) (positive : 0≤a)
    (halfAngle : 3≤4*a^2) (cosBound : b≤1) :
    1 < D^2*(3+2*(2*a^2-1)-4*a*b) := by
  have aa : (6/7 : ℝ)≤a := by
    by_contra! small
    have prod := mul_pos (sub_pos.mpr small)
      (show 0<(6/7 : ℝ)+a by linarith only [positive])
    nlinarith only [prod,halfAngle]
  have sq := mul_nonneg (show 0≤2*a-1-5/7 by linarith only [aa])
    (show 0≤2*a-1+5/7 by linarith only [aa])
  have extra := mul_nonneg positive (sub_nonneg.mpr cosBound)
  have expr : (5/7 : ℝ)^2 ≤ 3+2*(2*a^2-1)-4*a*b := by
    nlinarith only [sq,extra]
  have ff := mul_nonneg (sub_nonneg.mpr ratio)
    (show 0≤3+2*(2*a^2-1)-4*a*b by nlinarith only [expr])
  nlinarith only [ff,expr]

end Erdos132.DiameterPathGeometry

#print axioms Erdos132.DiameterPathGeometry.strip_distance_lt_one
#print axioms Erdos132.DiameterPathGeometry.cycle_midpoint_square
#print axioms Erdos132.DiameterPathGeometry.cycle_midpoint_above
#print axioms Erdos132.DiameterPathGeometry.triangle_leaf_pair_gap
