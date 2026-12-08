import Mathlib

namespace Erdos132.EvenRegularHullSigns

noncomputable section
def denom (w : ℝ) := 5+10*w+w^2
def cosOne (w : ℝ) := (5+2*w+w^2)/denom w
def radius (w : ℝ) := (5-2*w-3*w^2)/denom w
def cosTwo (w : ℝ) := 2*(cosOne w)^2-1
def cosThree (w : ℝ) := 4*(cosOne w)^3-3*cosOne w
def junctionSq (w : ℝ) := 1+radius w^2+2*radius w*cosThree w
def midpointSq (w : ℝ) := 1+(2*cosOne w-1)^2+2*(2*cosOne w-1)*cosTwo w

theorem all_single_distances (w : ℝ) (lo : 0<w) (hi : w<1/5) :
    0 < 1 - radius w ^ 2 + 2*radius w*(cosTwo w-cosOne w*radius w) := by
  have hx : 0 < 5*w := by positivity
  have hy : 0 < 1-5*w := by linarith only [hi]
  have hd : 0 < denom w := by unfold denom; positivity
  have hn : 5+10*w+w^2 ≠ 0 := ne_of_gt hd
  have iden : (625 * denom w^3) * (1 - radius w ^ 2 + 2*radius w*(cosTwo w-cosOne w*radius w)) =
      w^2 * (900000*(1-5*w)^4 +
      3864000*(5*w)^1*(1-5*w)^3 +
      6208000*(5*w)^2*(1-5*w)^2 +
      4423680*(5*w)^3*(1-5*w)^1 +
      1179648*(5*w)^4) := by
    simp only [junctionSq,midpointSq,cosThree,cosTwo,cosOne,radius,denom]
    field_simp [hn] <;> ring
  have positive : 0 < (625 * denom w^3) * (1 - radius w ^ 2 + 2*radius w*(cosTwo w-cosOne w*radius w)) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)) positive

theorem junction_above_hull (w : ℝ) (lo : 0<w) (hi : w<1/5) :
    0 < junctionSq w - 4*cosTwo w^2 := by
  have hx : 0 < 5*w := by positivity
  have hy : 0 < 1-5*w := by linarith only [hi]
  have hd : 0 < denom w := by unfold denom; positivity
  have hn : 5+10*w+w^2 ≠ 0 := ne_of_gt hd
  have iden : (15625 * denom w^4) * (junctionSq w - 4*cosTwo w^2) =
      w^1 * (125000000*(1-5*w)^6 +
      760000000*(5*w)^1*(1-5*w)^5 +
      1916000000*(5*w)^2*(1-5*w)^4 +
      2563072000*(5*w)^3*(1-5*w)^3 +
      1918361600*(5*w)^4*(1-5*w)^2 +
      761528320*(5*w)^5*(1-5*w)^1 +
      125239296*(5*w)^6) := by
    simp only [junctionSq,midpointSq,cosThree,cosTwo,cosOne,radius,denom]
    field_simp [hn] <;> ring
  have positive : 0 < (15625 * denom w^4) * (junctionSq w - 4*cosTwo w^2) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)) positive

theorem junction_below_second_inner (w : ℝ) (lo : 0<w) (hi : w<1/5) :
    0 < 4*radius w^2*cosOne w^2 - junctionSq w := by
  have hx : 0 < 5*w := by positivity
  have hy : 0 < 1-5*w := by linarith only [hi]
  have hd : 0 < denom w := by unfold denom; positivity
  have hn : 5+10*w+w^2 ≠ 0 := ne_of_gt hd
  have iden : (78125 * denom w^4) * (4*radius w^2*cosOne w^2 - junctionSq w) =
      w^1 * (312500000*(1-5*w)^7 +
      2125000000*(5*w)^1*(1-5*w)^6 +
      6112000000*(5*w)^2*(1-5*w)^5 +
      9606720000*(5*w)^3*(1-5*w)^4 +
      8867840000*(5*w)^4*(1-5*w)^3 +
      4770611200*(5*w)^5*(1-5*w)^2 +
      1367080960*(5*w)^6*(1-5*w)^1 +
      157089792*(5*w)^7) := by
    simp only [junctionSq,midpointSq,cosThree,cosTwo,cosOne,radius,denom]
    field_simp [hn] <;> ring
  have positive : 0 < (78125 * denom w^4) * (4*radius w^2*cosOne w^2 - junctionSq w) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)) positive

theorem midpoint_above_second_inner (w : ℝ) (lo : 0<w) (hi : w<1/5) :
    0 < midpointSq w - 4*radius w^2*cosOne w^2 := by
  have hx : 0 < 5*w := by positivity
  have hy : 0 < 1-5*w := by linarith only [hi]
  have hd : 0 < denom w := by unfold denom; positivity
  have hn : 5+10*w+w^2 ≠ 0 := ne_of_gt hd
  have iden : (78125 * denom w^4) * (midpointSq w - 4*radius w^2*cosOne w^2) =
      w^1 * (312500000*(1-5*w)^7 +
      2300000000*(5*w)^1*(1-5*w)^6 +
      7316000000*(5*w)^2*(1-5*w)^5 +
      13033760000*(5*w)^3*(1-5*w)^4 +
      14038016000*(5*w)^4*(1-5*w)^3 +
      9133977600*(5*w)^5*(1-5*w)^2 +
      3321446400*(5*w)^6*(1-5*w)^1 +
      520224768*(5*w)^7) := by
    simp only [junctionSq,midpointSq,cosThree,cosTwo,cosOne,radius,denom]
    field_simp [hn] <;> ring
  have positive : 0 < (78125 * denom w^4) * (midpointSq w - 4*radius w^2*cosOne w^2) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)) positive

theorem midpoint_below_diameter (w : ℝ) (lo : 0<w) (hi : w<1/5) :
    0 < 4*radius w^2 - midpointSq w := by
  have hx : 0 < 5*w := by positivity
  have hy : 0 < 1-5*w := by linarith only [hi]
  have hd : 0 < denom w := by unfold denom; positivity
  have hn : 5+10*w+w^2 ≠ 0 := ne_of_gt hd
  have iden : (3125 * denom w^3) * (4*radius w^2 - midpointSq w) =
      w^1 * (2500000*(1-5*w)^5 +
      11000000*(5*w)^1*(1-5*w)^4 +
      18592000*(5*w)^2*(1-5*w)^3 +
      14784000*(5*w)^3*(1-5*w)^2 +
      5294080*(5*w)^4*(1-5*w)^1 +
      602112*(5*w)^5) := by
    simp only [junctionSq,midpointSq,cosThree,cosTwo,cosOne,radius,denom]
    field_simp [hn] <;> ring
  have positive : 0 < (3125 * denom w^3) * (4*radius w^2 - midpointSq w) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) bad)) positive

#print axioms all_single_distances
#print axioms junction_above_hull
#print axioms junction_below_second_inner
#print axioms midpoint_above_second_inner
#print axioms midpoint_below_diameter
end
end Erdos132.EvenRegularHullSigns
