import FourDiskDiameter
import Mathlib.Tactic

namespace Erdos132.FourDisks
open Erdos132.PlanarGram

/-- Three pairwise separated equal length segments give the sharp squared limit 4/3.
All twelve distances between endpoints of different segments are at most one. -/
theorem three_matching_edges {D : ℝ} (hD : 1<D) (a b c d x y : Plane)
    (ab : sqDist a b=D^2) (cd : sqDist c d=D^2) (xy : sqDist x y=D^2)
    (ac : sqDist a c≤1) (ad : sqDist a d≤1) (bc : sqDist b c≤1) (bd : sqDist b d≤1)
    (ax : sqDist a x≤1) (ay : sqDist a y≤1) (bx : sqDist b x≤1) (byEdge : sqDist b y≤1)
    (cx : sqDist c x≤1) (cy : sqDist c y≤1) (dx : sqDist d x≤1) (dy : sqDist d y≤1) :
    3*D^2≤4 := by
  have bound := four_disk_diameter hD a b c d x y ab cd ac ad bc bd ax ay bx byEdge cx cy dx dy
  have posD : 0<D := by linarith only [hD]
  have nonnegXY : 0≤dist x y := dist_nonneg
  have equal : dist x y=D := by
    change (dist x y)^2=D^2 at xy
    have factor : (dist x y-D)*(dist x y+D)=0 := by nlinarith only [xy]
    rcases mul_eq_zero.mp factor with h|h
    · linarith only [h]
    · linarith only [h,nonnegXY,posD]
  rw [equal] at bound
  let A := Real.sqrt (D^2-1)
  have hA : 0≤A := Real.sqrt_nonneg _
  have sqA : A^2=D^2-1 := Real.sq_sqrt (by nlinarith only [hD,sq_nonneg (D-1)])
  have total : D+A≤Real.sqrt 3 := by dsimp [A]; linarith only [bound]
  have square : (D+A)^2≤3 := by
    have tmp := mul_le_mul total total (add_nonneg posD.le hA) (Real.sqrt_nonneg 3)
    nlinarith only [tmp,Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have left : 0≤D*A := mul_nonneg posD.le hA
  have linear : D*A≤2-D^2 := by nlinarith only [square,sqA]
  have squared := mul_le_mul linear linear left (left.trans linear)
  have product := congrArg (fun t : ℝ => D^2*t) sqA
  nlinarith only [squared,product]

/-- No unit pair can belong to the common disks above the sharp compression threshold. -/
theorem four_disks_no_unit {D : ℝ} (hD : 1<D)
    (ratio : 5-2*Real.sqrt 3<D^2) (a b c d x y : Plane)
    (ab : sqDist a b=D^2) (cd : sqDist c d=D^2)
    (ac : sqDist a c≤1) (ad : sqDist a d≤1) (bc : sqDist b c≤1) (bd : sqDist b d≤1)
    (ax : sqDist a x≤1) (ay : sqDist a y≤1) (bx : sqDist b x≤1) (byEdge : sqDist b y≤1)
    (cx : sqDist c x≤1) (cy : sqDist c y≤1) (dx : sqDist d x≤1) (dy : sqDist d y≤1) :
    dist x y<1 := by
  have bound := four_disk_diameter hD a b c d x y ab cd ac ad bc bd ax ay bx byEdge cx cy dx dy
  have sqA : (Real.sqrt (D^2-1))^2=D^2-1 := Real.sq_sqrt (by nlinarith only [hD,sq_nonneg (D-1)])
  have sqThree : (Real.sqrt 3)^2=(3:ℝ) := Real.sq_sqrt (by norm_num)
  have smaller : Real.sqrt 3-1 < Real.sqrt (D^2-1) := by
    by_contra! weak
    have nonneg := Real.sqrt_nonneg (D^2-1)
    have squared := mul_le_mul weak weak nonneg (nonneg.trans weak)
    nlinarith only [squared,sqA,sqThree,ratio]
  linarith only [smaller,bound]

end Erdos132.FourDisks

#print axioms Erdos132.FourDisks.three_matching_edges
#print axioms Erdos132.FourDisks.four_disks_no_unit
