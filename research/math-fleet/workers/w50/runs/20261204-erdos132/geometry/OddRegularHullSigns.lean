import Mathlib

namespace Erdos132.OddRegularHullSigns

noncomputable section
def cosOne (t : ℝ) := 2*t^2-1
def cosTwo (t : ℝ) := 2*(cosOne t)^2-1
def cosThree (t : ℝ) := 4*(cosOne t)^3-3*cosOne t
def cosFive (t : ℝ) := 16*(cosOne t)^5-20*(cosOne t)^3+5*cosOne t
def side (t : ℝ) := 8*t^3-6*t
def diam (t : ℝ) := 2*t
def third (t : ℝ) := 32*t^5-40*t^3+10*t

theorem positive_d_minus_one (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < side t - 1 := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 34328125000 * (side t - 1) =
      (8563803*(500*(1-t))^3 +
      32503500*(500*t-487)^1*(500*(1-t))^2 +
      39562500*(500*t-487)^2*(500*(1-t))^1 +
      15625000*(500*t-487)^3) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 34328125000 * (side t - 1) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

theorem three_cosine (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < cosThree t := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 2356840332031250000000 * (cosThree t) =
      (96816940572809*(500*(1-t))^6 +
      910454297871000*(500*t-487)^1*(500*(1-t))^5 +
      3158366830875000*(500*t-487)^2*(500*(1-t))^4 +
      5468733375000000*(500*t-487)^3*(500*(1-t))^3 +
      5108378906250000*(500*t-487)^4*(500*(1-t))^2 +
      2472656250000000*(500*t-487)^5*(500*(1-t))^1 +
      488281250000000*(500*t-487)^6) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 2356840332031250000000 * (cosThree t) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

theorem secondary_beyond_disk (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < 1 + (side t-1)^2 + 2*(side t-1)*cosTwo t - 4*(side t-cosOne t)^2 := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 589210083007812500000 * (1 + (side t-1)^2 + 2*(side t-1)*cosTwo t - 4*(side t-cosOne t)^2) =
      (1-t)^1 * (1294786969666441*(500*(1-t))^6 +
      7497642334180750*(500*t-487)^1*(500*(1-t))^5 +
      18021979453437500*(500*t-487)^2*(500*(1-t))^4 +
      23004592843750000*(500*t-487)^3*(500*(1-t))^3 +
      16436445312500000*(500*t-487)^4*(500*(1-t))^2 +
      6227539062500000*(500*t-487)^5*(500*(1-t))^1 +
      976562500000000*(500*t-487)^6) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 589210083007812500000 * (1 + (side t-1)^2 + 2*(side t-1)*cosTwo t - 4*(side t-cosOne t)^2) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

theorem diameter_exceeds_old (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < diam t*(side t-1) - third t := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 55783203125000 * (diam t*(side t-1) - third t) =
      (1-t)^1 * (17827147811*(500*(1-t))^4 +
      76643556750*(500*t-487)^1*(500*(1-t))^3 +
      123238312500*(500*t-487)^2*(500*(1-t))^2 +
      87859375000*(500*t-487)^3*(500*(1-t))^1 +
      23437500000*(500*t-487)^4) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 55783203125000 * (diam t*(side t-1) - third t) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

theorem diameter_exceeds_one (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < diam t*(side t-1) - 1 := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 111566406250000 * (diam t*(side t-1) - 1) =
      (264322061*(500*(1-t))^4 +
      4486106000*(500*t-487)^1*(500*(1-t))^3 +
      12081187500*(500*t-487)^2*(500*(1-t))^2 +
      11765625000*(500*t-487)^3*(500*(1-t))^1 +
      3906250000*(500*t-487)^4) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 111566406250000 * (diam t*(side t-1) - 1) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

theorem third_shell_below_inner (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < (side t-1)*(cosThree t-cosFive t) - (2-side t)^2 := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 1388674087672293186187744140625000000000000 * ((side t-1)*(cosThree t-cosFive t) - (2-side t)^2) =
      (1-t)^1 * (604258379949672708034873944481*(500*(1-t))^12 +
      9370516575213974152604060759500*(500*t-487)^1*(500*(1-t))^11 +
      64089254718684023724627068812500*(500*t-487)^2*(500*(1-t))^10 +
      258627530665675579232947296875000*(500*t-487)^3*(500*(1-t))^9 +
      690677266661747743107046875000000*(500*t-487)^4*(500*(1-t))^8 +
      1291840942727674573142578125000000*(500*t-487)^5*(500*(1-t))^7 +
      1740736180526763985839843750000000*(500*t-487)^6*(500*(1-t))^6 +
      1706501524665932373046875000000000*(500*t-487)^7*(500*(1-t))^5 +
      1209977189296081542968750000000000*(500*t-487)^8*(500*(1-t))^4 +
      605910657653808593750000000000000*(500*t-487)^9*(500*(1-t))^3 +
      203609706878662109375000000000000*(500*t-487)^10*(500*(1-t))^2 +
      41257381439208984375000000000000*(500*t-487)^11*(500*(1-t))^1 +
      3814697265625000000000000000000*(500*t-487)^12) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 1388674087672293186187744140625000000000000 * ((side t-1)*(cosThree t-cosFive t) - (2-side t)^2) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

theorem two_radii_separate (t : ℝ) (lo : 487/500<t) (hi : t<1) :
    0 < diam t*(diam t-2) + 2*(cosOne t*(diam t-1)-cosThree t) := by
  have hx : 0 < 500*t-487 := by linarith only [lo]
  have h1 : 0 < 1-t := sub_pos.mpr hi
  have hy : 0 < 500*(1-t) := by positivity
  have iden : 181295410156250000 * (diam t*(diam t-2) + 2*(cosOne t*(diam t-1)-cosThree t)) =
      (1-t)^1 * (22602186061707*(500*(1-t))^5 +
      117473959058000*(500*t-487)^1*(500*(1-t))^4 +
      244145350750000*(500*t-487)^2*(500*(1-t))^3 +
      253621234375000*(500*t-487)^3*(500*(1-t))^2 +
      131691406250000*(500*t-487)^4*(500*(1-t))^1 +
      27343750000000*(500*t-487)^5) := by
    simp only [cosFive, cosThree, cosTwo, cosOne, side, diam, third]
    ring
  have positive : 0 < 181295410156250000 * (diam t*(diam t-2) + 2*(cosOne t*(diam t-1)-cosThree t)) := by
    rw [iden]
    positivity
  by_contra! bad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by norm_num) bad)) positive

#print axioms positive_d_minus_one
#print axioms three_cosine
#print axioms secondary_beyond_disk
#print axioms diameter_exceeds_old
#print axioms diameter_exceeds_one
#print axioms third_shell_below_inner
#print axioms two_radii_separate
end
end Erdos132.OddRegularHullSigns
