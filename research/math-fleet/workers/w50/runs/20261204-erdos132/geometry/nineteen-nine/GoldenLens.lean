import Mathlib

namespace Erdos132.GoldenLens

abbrev Point := ℝ × ℝ
def sq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def lens (D : ℝ) (p : Point) : Prop := (D/2+|p.1|)^2+|p.2|^2 ≤ 1

theorem lens_of_disks (D : ℝ) (p : Point)
    (left : (p.1+D/2)^2+p.2^2≤1) (right : (p.1-D/2)^2+p.2^2≤1) : lens D p := by
  unfold lens
  rw [sq_abs]
  by_cases h : 0≤p.1
  · rw [abs_of_nonneg h]
    nlinarith
  · rw [abs_of_neg (lt_of_not_ge h)]
    nlinarith

private theorem diff (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private theorem strictSq {a b : ℝ} (ha : 0≤a) (h : a<b) : a^2<b^2 := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0<b+a by linarith)]

private theorem weakSq {a b : ℝ} (ha : 0≤a) (h : a≤b) : a^2≤b^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤b+a by linarith)]

private theorem xcap (D : ℝ) (p : Point) (hd : 323/200<D) (hl : lens D p)
    (r t : ℝ) (hr : 0≤r) (ht : 0≤t) (hy : r≤|p.2|)
    (budget : 1≤(323/400+t)^2+r^2) : |p.1|<t := by
  by_contra! bad
  unfold lens at hl
  have a := strictSq (show 0≤323/400+t by linarith) (show 323/400+t<D/2+|p.1| by linarith)
  have b := weakSq hr hy
  linarith

private theorem ycap (D : ℝ) (p : Point) (hd : 323/200<D) (hl : lens D p) :
    |p.2|<59/100 := by
  by_contra! bad
  unfold lens at hl
  have a := strictSq (by norm_num : (0:ℝ)≤323/400)
    (show 323/400<D/2+|p.1| by linarith [abs_nonneg p.1])
  have b := weakSq (by norm_num : (0:ℝ)≤59/100) bad
  linarith

private theorem partner_height (p q : Point) (unit : sq p q=1) (w r : ℝ)
    (px : |p.1|<w/2) (qx : |q.1|<w/2) (qy : |q.2|<59/100)
    (budget : w^2+(r+59/100)^2≤1) : r<|p.2| := by
  by_contra! bad
  have dx := strictSq (abs_nonneg (p.1-q.1))
    (show |p.1-q.1|<w by linarith [diff p.1 q.1])
  have dy := weakSq (abs_nonneg (p.2-q.2))
    (show |p.2-q.2|≤r+59/100 by linarith [diff p.2 q.2])
  rw [sq_abs] at dx dy
  unfold sq at unit
  linarith

/-- Every site touching a unit edge in the two-disk lens lies in a pair of separated caps. -/
theorem active_caps (D : ℝ) (S : Set Point) (hd : 323/200<D)
    (inside : ∀ p ∈ S, lens D p)
    (mate : ∀ p ∈ S, ∃ q ∈ S, sq p q=1) (p : Point) (hp : p∈S) :
    |p.1|<1/8 ∧ 37/100<|p.2| ∧ |p.2|<59/100 := by
  have init (z : Point) (hz : z∈S) : |z.1|<(39/100)/2 :=
    xcap D z hd (inside z hz) 0 _ (by norm_num) (by norm_num) (abs_nonneg _) (by norm_num)
  have first (z : Point) (hz : z∈S) : 33/100<|z.2| := by
    obtain ⟨w,hw,unit⟩ := mate z hz
    exact partner_height z w unit (39/100) (33/100)
      (init z hz) (init w hw) (ycap D w hd (inside w hw)) (by norm_num)
  have mid (z : Point) (hz : z∈S) : |z.1|<(28/100)/2 :=
    xcap D z hd (inside z hz) (33/100) _ (by norm_num) (by norm_num) (first z hz).le (by norm_num)
  obtain ⟨q,hq,unit⟩ := mate p hp
  have high := partner_height p q unit (28/100) (37/100)
    (mid p hp) (mid q hq) (ycap D q hd (inside q hq)) (by norm_num)
  exact ⟨xcap D p hd (inside p hp) (37/100) (1/8) (by norm_num) (by norm_num)
    high.le (by norm_num), high, ycap D p hd (inside p hp)⟩

theorem same_cap (p q : Point) (px : |p.1|<1/8) (qx : |q.1|<1/8)
    (py : 37/100<|p.2| ∧ |p.2|<59/100) (qy : 37/100<|q.2| ∧ |q.2|<59/100)
    (side : (0≤p.2 ∧ 0≤q.2) ∨ (p.2≤0 ∧ q.2≤0)) : sq p q < (34/100:ℝ)^2 := by
  have dx := strictSq (abs_nonneg (p.1-q.1))
    (show |p.1-q.1|<1/4 by linarith [diff p.1 q.1])
  have hy : |p.2-q.2|<22/100 := by
    rcases side with ⟨a,b⟩|⟨a,b⟩
    · simp only [abs_of_nonneg a] at py
      simp only [abs_of_nonneg b] at qy
      exact abs_lt.mpr ⟨by linarith [py.1,qy.2], by linarith [py.2,qy.1]⟩
    · simp only [abs_of_nonpos a] at py
      simp only [abs_of_nonpos b] at qy
      exact abs_lt.mpr ⟨by linarith [py.2,qy.1], by linarith [py.1,qy.2]⟩
  have dy := strictSq (abs_nonneg _) hy
  rw [sq_abs] at dx dy
  unfold sq
  linarith

theorem opposite_caps (p q : Point) (py : 37/100<p.2) (qy : q.2 < -(37/100)) :
    (74/100:ℝ)^2<sq p q := by
  have d := strictSq (by norm_num : (0:ℝ)≤74/100) (show 74/100<p.2-q.2 by linarith)
  unfold sq
  linarith [sq_nonneg (p.1-q.1)]


/-- In midpoint coordinates, scale the unit circle center about one endpoint
by the diameter r. The residual between it and the diameter-circle center
has squared norm at most (r-1)^2 times the short chord squared divided by three. -/
theorem close_diameter_mate {r s h k : ℝ} (hr : 1<r) (hs : 0≤s) (hs1 : s≤1)
    (hh0 : 0≤h) (hk0 : 0≤k) (unit : h^2+s^2/4=1) (diam : k^2+s^2/4=r^2) :
    3*(((r-1)*s/2)^2+(k-r*h)^2)≤(r-1)^2*s^2 := by
  let e := (r-1)*s/2
  have e0 : 0≤e := by dsimp [e]; positivity
  have r0 : 0<r := by linarith
  have rt : 0≤Real.sqrt 3 := Real.sqrt_nonneg _
  have rt2 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have ss := weakSq hs hs1
  have half : Real.sqrt 3/2≤h := by
    by_contra! bad
    have opp := strictSq hh0 bad
    nlinarith only [opp,rt2,ss,unit]
  have difference : (k-r*h)*(k+r*h)=e*((r+1)*s/2) := by
    dsimp [e]
    linear_combination diam-r^2*unit
  have height : 0≤k-r*h := by
    by_contra! bad
    have kh : 0<k+r*h := by linarith [mul_nonneg r0.le hh0]
    have lhs := mul_neg_of_neg_of_pos bad kh
    have rhs : 0≤e*((r+1)*s/2) := by positivity
    linarith
  have lower : Real.sqrt 3*r≤k+r*h := by
    have m := mul_le_mul_of_nonneg_left half r0.le
    linarith
  have upper : (r+1)*s/2≤r := by
    have m := mul_le_mul_of_nonneg_left hs1 (show 0≤r+1 by linarith)
    linarith
  have small : (k-r*h)*Real.sqrt 3≤e := by
    by_contra! bad
    have st := mul_lt_mul_of_pos_right bad r0
    have a := mul_le_mul_of_nonneg_left lower height
    have b := mul_le_mul_of_nonneg_left upper e0
    nlinarith only [st,a,b,difference]
  have sqr := weakSq (mul_nonneg height rt) small
  have scale := congrArg (fun z : ℝ => z*(k-r*h)^2) rt2
  dsimp [e] at sqr
  dsimp only at scale
  nlinarith only [sqr,scale]

/-- The polygon-corner contraction is incompatible with a distinguishing
diameter neighbor of the two resulting circle centers. -/
theorem corner_gap_contradiction {D L a b x : ℝ}
    (positive_length : 0 < L) (strict_gap : L < D)
    (span : 3 * (a + b) ≤ 4 * L)
    (comparison : Real.sqrt 3 * L * x ≤ (D - L) * (a + b))
    (separation : D - L ≤ x) : False := by
  have root_nonnegative : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have root_squared : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have root_bound : 4 < 3 * Real.sqrt 3 := by
    nlinarith
  have gap_positive : 0 < D - L := sub_pos.mpr strict_gap
  have lower := mul_le_mul_of_nonneg_left separation
    (mul_nonneg root_nonnegative positive_length.le)
  have upper := mul_le_mul_of_nonneg_left span gap_positive.le
  have strict := mul_pos (sub_pos.mpr root_bound)
    (mul_pos gap_positive positive_length)
  nlinarith only [lower, upper, comparison, strict]

#print axioms corner_gap_contradiction

#print axioms close_diameter_mate

end Erdos132.GoldenLens

#print axioms Erdos132.GoldenLens.lens_of_disks
#print axioms Erdos132.GoldenLens.active_caps
#print axioms Erdos132.GoldenLens.same_cap
#print axioms Erdos132.GoldenLens.opposite_caps
