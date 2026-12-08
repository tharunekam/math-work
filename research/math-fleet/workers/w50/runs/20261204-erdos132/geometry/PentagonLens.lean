import Mathlib

namespace Erdos132.PentagonLens

private theorem sq_upper {x b : ℝ} (hp : 0≤b) (h : x^2<b^2) : x<b := by
  by_contra! no
  have bad := mul_self_le_mul_self hp no
  nlinarith only [h,bad]

/-- The normalized diameter satisfying the pentagon equality exceeds
the rational constant used in the four-disk estimate. -/
theorem golden_lower {D : ℝ} (pos : 1<D) (gold : D^2=D+1) : 1618/1000<D := by
  by_contra! small
  have bad := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr small)
    (show 0≤D+1618/1000-1 by linarith only [pos])
  nlinarith only [gold,bad]

/-- Certified rational height bound for the upper two vertices. -/
theorem trapezoid_height {D a H : ℝ} (low : 1618/1000<D) (ap : 0≤a)
    (offset : 2*D*a=1) (hp : 0≤H) (leg : a^2+H^2=1) : 95/100<H := by
  have aa : a<31/100 := by
    by_contra! h
    have big := mul_le_mul_of_nonneg_left h (by linarith only [low] : 0≤D)
    nlinarith only [big,low,offset]
  by_contra! bad
  have capA := mul_self_le_mul_self ap aa.le
  have capH := mul_self_le_mul_self hp bad
  nlinarith only [leg,capA,capH]

/-- Bounds for both coordinates, with a tighter width in the upper part
of the intersection. a is the absolute horizontal displacement. -/
theorem enclosure {D H a y : ℝ} (dl : 1618/1000<D) (hl : 95/100<H)
    (ap : 0≤a) (lower : (a+D/2)^2+y^2≤1)
    (upper : (a+1/2)^2+(y-H)^2≤1) :
    a<20/100 ∧ 8/100<y ∧ y<59/100 ∧ (35/100≤y → a<14/100) := by
  have u : (809/1000:ℝ)≤a+D/2 := by linarith only [ap,dl]
  have lowSquare := mul_self_le_mul_self (by norm_num : (0:ℝ)≤809/1000) u
  have v : (1/2:ℝ)≤a+1/2 := by linarith only [ap]
  have topSquare := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1/2) v
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! large
    have z : (1009/1000:ℝ)≤a+D/2 := by linarith only [large,dl]
    have zz := mul_self_le_mul_self (by norm_num : (0:ℝ)≤1009/1000) z
    nlinarith only [zz,lower,sq_nonneg y]
  · have yh : H-y<87/100 := sq_upper (by norm_num) (by nlinarith only [upper,topSquare])
    linarith only [yh,hl]
  · apply sq_upper (by norm_num)
    nlinarith only [lowSquare,lower]
  · intro high
    by_contra! wide
    have z : (949/1000:ℝ)≤a+D/2 := by linarith only [wide,dl]
    have zz := mul_self_le_mul_self (by norm_num : (0:ℝ)≤949/1000) z
    have yy := mul_self_le_mul_self (by norm_num : (0:ℝ)≤35/100) high
    nlinarith only [zz,yy,lower]

/-- Strict separation of the small internal distances from any distance
between a diameter endpoint and a point within unit distance of its mate. -/
theorem separated {D dx dy : ℝ} (dl : 1618/1000<D) (xp : 0≤dx) (yp : 0≤dy)
    (width : (dx≤40/100 ∧ dy≤27/100) ∨ (dx≤34/100 ∧ dy≤51/100)) :
    dx^2+dy^2 < (D-1)^2 := by
  have lo : (615/1000:ℝ)≤D-1 := by linarith only [dl]
  have ls := mul_self_le_mul_self (by norm_num : (0:ℝ)≤615/1000) lo
  rcases width with h|h <;>
    have hx := mul_self_le_mul_self xp h.1 <;>
    have hy := mul_self_le_mul_self yp h.2 <;>
    nlinarith only [hx,hy,ls]

#print axioms golden_lower
#print axioms trapezoid_height
#print axioms enclosure
#print axioms separated
end Erdos132.PentagonLens
