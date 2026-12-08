import Mathlib
import PlanarGram
import ResiduePinCut

namespace Erdos132.MidpointLens
open Erdos132.PlanarGram

/-- Four cross squares recover the two pair squares and the squared
difference of their doubled midpoints. -/
theorem four_cross (a b p q : Plane) :
    sqDist a p + sqDist a q + sqDist b p + sqDist b q =
    sqDist a b + sqDist p q +
      (a 0+b 0-p 0-q 0)^2 + (a 1+b 1-p 1-q 1)^2 := by
  simp only [sqDist_coords]
  ring

/-- At square gap at least three any second-length pair in the intersection
of two subdiameter disks forces equality of midpoints and disk contacts. -/
theorem lens_equality (a b p q : Plane) {s : ℝ}
    (gap : 3*s≤sqDist a b) (edge : sqDist p q=s)
    (ap : sqDist a p≤s) (aq : sqDist a q≤s)
    (bp : sqDist b p≤s) (bq : sqDist b q≤s) :
    sqDist a b=3*s ∧ sqDist a p=s ∧ sqDist a q=s ∧ sqDist b p=s ∧ sqDist b q=s ∧
      a 0+b 0=p 0+q 0 ∧ a 1+b 1=p 1+q 1 := by
  have id := four_cross a b p q
  let x := a 0+b 0-p 0-q 0
  let y := a 1+b 1-p 1-q 1
  change sqDist a p+sqDist a q+sqDist b p+sqDist b q =
    sqDist a b+sqDist p q+x^2+y^2 at id
  have zeroX : x^2=0 := by linarith only [id,gap,edge,ap,aq,bp,bq,sq_nonneg x,sq_nonneg y]
  have zeroY : y^2=0 := by linarith only [id,gap,edge,ap,aq,bp,bq,sq_nonneg x,sq_nonneg y]
  have hx : x=0 := by nlinarith only [zeroX]
  have hy : y=0 := by nlinarith only [zeroY]
  dsimp [x] at hx
  dsimp [y] at hy
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [id,gap,edge,ap,aq,bp,bq,zeroX,zeroY,hx,hy]

/-- Two different leaves cannot share an internal second-length pair in
their common disks with the hub. -/
theorem no_isolate_pair (a b c p q : Plane) {s : ℝ}
    (distinct : b≠c) (ab : 3*s≤sqDist a b) (ac : 3*s≤sqDist a c)
    (edge : sqDist p q=s) (ap : sqDist a p≤s) (aq : sqDist a q≤s)
    (bp : sqDist b p≤s) (bq : sqDist b q≤s)
    (cp : sqDist c p≤s) (cq : sqDist c q≤s) : False := by
  obtain ⟨_,_,_,_,_,b0,b1⟩ := lens_equality a b p q ab edge ap aq bp bq
  obtain ⟨_,_,_,_,_,c0,c1⟩ := lens_equality a c p q ac edge ap aq cp cq
  apply distinct
  ext i
  fin_cases i
  · linarith only [b0,c0]
  · linarith only [b1,c1]

/-- The near diameter endpoint is strictly farther from an extra site on
an arc of the exceptional rhombus than either vertical tip. -/
theorem arc_near_beats_tips {k x y : ℝ} (kp : 0<k) (kk : k^2=3)
    (xp : 0<x) (cap : x≤1-k/2) (yp : 0≤y) (disk : x^2+y^2+k*x≤1/4) :
    x^2+y^2+1/4+y < x^2+y^2+3/4-k*x := by
  have k1 : 3/2<k := by nlinarith only [kk,kp]
  have k2 : k<2 := by nlinarith only [kk,kp]
  have x1 : x<1/4 := by linarith only [cap,k1]
  have pos : 0<1/2-k*x := by linarith only [mul_lt_mul_of_pos_right k2 xp,x1]
  have id : (1/2-k*x)^2-y^2 = 1/4-k*x-y^2+k^2*x^2 := by ring
  rw [kk] at id
  have more : y^2<(1/2-k*x)^2 := by nlinarith only [id,disk,sq_pos_of_pos xp]
  have step : y<1/2-k*x := by
    by_contra! bad
    have contra := mul_self_le_mul_self pos.le bad
    nlinarith only [contra,more]
  linarith only [step]

#print axioms four_cross
#print axioms lens_equality
#print axioms no_isolate_pair
#print axioms arc_near_beats_tips
#print axioms Erdos132.ResiduePinCut.variance_cut
#print axioms Erdos132.ResiduePinCut.near_balanced_slack
end Erdos132.MidpointLens
