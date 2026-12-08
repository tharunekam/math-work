import PlanarGram
import Mathlib.Tactic

namespace Erdos132.RingDiameter
open Erdos132.PlanarGram

/-- A strictly intermediate direction is a positive combination of the two outer rays. -/
def BetweenRays (c a p b : Plane) : Prop :=
  ∃ u v : ℝ, 0<u ∧ 0<v ∧ ∀ i : Fin 2, p i-c i=u*(a i-c i)+v*(b i-c i)

/-- A positive linear combination which returns to the same circle uses total weight above one. -/
theorem strict_weights {c a p b : Plane} {u v R : ℝ} (hu : 0<u) (hv : 0<v)
    (rpos : 0<R) (ab : a≠b) (ra : sqDist c a=R) (rp : sqDist c p=R) (rb : sqDist c b=R)
    (coords : ∀ i : Fin 2, p i-c i=u*(a i-c i)+v*(b i-c i)) : 1<u+v := by
  have px : p 0=c 0+u*(a 0-c 0)+v*(b 0-c 0) := by linarith only [coords 0]
  have py : p 1=c 1+u*(a 1-c 1)+v*(b 1-c 1) := by linarith only [coords 1]
  have expand : sqDist c p+u*v*sqDist a b=(u+v)*(u*sqDist c a+v*sqDist c b) := by
    simp only [sqDist_coords,px,py]
    ring
  rw [ra,rp,rb] at expand
  have positive := mul_pos (mul_pos hu hv) (sqDist_pos ab)
  by_contra! small
  have first : 0≤1-(u+v)^2 := by
    have h := mul_le_mul small small (add_pos hu hv).le (by norm_num)
    nlinarith only [h]
  have remaining := mul_nonneg first rpos.le
  nlinarith only [expand,positive,remaining]

/-- An angularly intermediate point on a fixed ring cannot realize a maximal
unit distance when the comparison site satisfies the radial inequality. -/
theorem middle_strict {c a p b y : Plane} {R : ℝ} (rpos : 0<R) (ab : a≠b)
    (ra : sqDist c a=R) (rp : sqDist c p=R) (rb : sqDist c b=R)
    (mid : BetweenRays c a p b) (radial : 1<R+sqDist c y)
    (ya : sqDist y a≤1) (yb : sqDist y b≤1) : sqDist y p<1 := by
  obtain ⟨u,v,hu,hv,coords⟩ := mid
  have total := strict_weights hu hv rpos ab ra rp rb coords
  have px : p 0=c 0+u*(a 0-c 0)+v*(b 0-c 0) := by linarith only [coords 0]
  have py : p 1=c 1+u*(a 1-c 1)+v*(b 1-c 1) := by linarith only [coords 1]
  have expand : u*sqDist y a+v*sqDist y b-sqDist y p =
      (u+v-1)*sqDist c y+u*sqDist c a+v*sqDist c b-sqDist c p := by
    simp only [sqDist_coords,px,py]
    ring
  rw [ra,rb,rp] at expand
  have gain := mul_pos (sub_pos.mpr total) (sub_pos.mpr radial)
  have ua := mul_le_mul_of_nonneg_left ya hu.le
  have vb := mul_le_mul_of_nonneg_left yb hv.le
  nlinarith only [expand,gain,ua,vb]

/-- This includes every unit spoke and every diameter leaf, irrespective of their ratio. -/
theorem unit_or_larger_ring {c a p b y : Plane} {R : ℝ} (large : 1≤R) (ab : a≠b)
    (ra : sqDist c a=R) (rp : sqDist c p=R) (rb : sqDist c b=R)
    (mid : BetweenRays c a p b) (yc : c≠y) (ya : sqDist y a≤1) (yb : sqDist y b≤1) :
    sqDist y p<1 :=
  middle_strict (by linarith only [large]) ab ra rp rb mid
    (by linarith only [large,sqDist_pos yc]) ya yb

/-- Count the remaining unit edges once both circular sets have lost their intermediate sites. -/
theorem three_leaf_count {i b q core : Nat} (three : 3≤b)
    (cap : core≤i+2-(q-2)) (valid : q≤i) : q+core≤i+b+1 := by omega

/-- An abundant unit class in a one- or two-leaf star saturates its complementary core. -/
theorem saturated_count {n q core : Nat} (two : 2≤q) (valid : q<n)
    (cap : core≤n-q+1) (abundant : n<q+core) :
    core=n-q+1 ∧ q+core=n+1 := by omega

end Erdos132.RingDiameter

#print axioms Erdos132.RingDiameter.strict_weights
#print axioms Erdos132.RingDiameter.middle_strict
#print axioms Erdos132.RingDiameter.unit_or_larger_ring
#print axioms Erdos132.RingDiameter.three_leaf_count
#print axioms Erdos132.RingDiameter.saturated_count
