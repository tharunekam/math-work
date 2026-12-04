import QueueDegreeOneLowCoefficients

noncomputable section
namespace WastlundQueueDegreeOne

def tilt (m k b x : ℝ) := (b/k)*((x-1)/(b+x))*(m/(m-x))
def denom (m k b x : ℝ) (u : ℂ) :=
  1+(du m x:ℂ)-(dv m k b x:ℂ)*u

theorem tilt_identity {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 0 < x) (hm : x < m) :
    weight m x*(1-mark k b x)=(k-x)*tilt m k b x := by
  unfold weight mark tilt
  field_simp [hk.ne',show b+x ≠ 0 by linarith,show m-x ≠ 0 by linarith] <;> ring

theorem tilt_step {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 2 ≤ x) (hm : x < m) :
    tilt m k b (x-1) ≤ tilt m k b x := by
  have hL : (x-1-1)/(b+(x-1)) ≤ (x-1)/(b+x) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [hb]
  have hR : m/(m-(x-1)) ≤ m/(m-x) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  unfold tilt
  apply mul_le_mul (mul_le_mul_of_nonneg_left hL (div_nonneg hb hk.le)) hR
    (div_nonneg (by linarith) (by linarith))
  exact mul_nonneg (div_nonneg hb hk.le) (div_nonneg (by linarith) (by linarith))

theorem tilt_bound {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k)
    (hx : 1 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) : tilt m k b x ≤ 15/29 := by
  have hx0 : 0 < b+x := by linarith
  have hkb : 0 < k+b := by linarith
  have hp : 0 < m-x := by linarith
  have hleft : (b/k)*((x-1)/(b+x)) ≤ 1/2 := by
    have ha := (mark_bounds hk hb (by linarith : 0 < x) hxk).2
    have hae : (k+b)*x ≤ k*(b+x) := (div_le_one (mul_pos hk hx0)).mp ha
    have hid : (b/k)*((x-1)/(b+x)) = b*(x-1)/(k*(b+x)) := by field_simp [hk.ne',hx0.ne'] <;> ring
    rw [hid]
    apply (div_le_iff₀ (mul_pos hk hx0)).mpr
    nlinarith only [hae,mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ x by linarith),hb]
  have hright : m/(m-x) ≤ 30/29 := (div_le_iff₀ hp).mpr (by linarith)
  have hprod := mul_le_mul hleft hright (div_nonneg (by linarith) hp.le) (by norm_num)
  unfold tilt
  linarith only [hprod]

theorem low_denom {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hb1 : b ≤ k)
    (hx : 2 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    12/25 ≤ ‖denom m k b x u‖ := by
  have tr := tilt_step (m:=m) hk hb hx (by linarith)
  have tb := tilt_bound (m:=m) hk hb hb1 (by linarith : 1 ≤ x-1) (by linarith) hm
  have te := tilt_identity (m:=m) hk hb (by linarith : 0 < x) (by linarith)
  have tp := tilt_identity (m:=m) hk hb (by linarith : 0 < x-1) (by linarith)
  obtain ⟨hU,hV,hf⟩ := differences (m:=m) hk hb hx (by linarith)
  obtain ⟨_,_,_,_,hV0,_⟩ := low_coeff_bounds (m:=m) hk hb hb1 hx (by linarith)
  have he : 1+du m x-dv m k b x ≥ 1-tilt m k b (x-1) := by
    nlinarith only [te,tp,hU,hV,mul_le_mul_of_nonneg_left tr (sub_nonneg.mpr hxk)]
  have hz := mul_le_mul_of_nonneg_left ((Complex.re_le_norm u).trans hu) hV0
  have hr : (denom m k b x u).re=1+du m x-dv m k b x*u.re := by
    simp [denom,Complex.mul_re]
  have hn := Complex.re_le_norm (denom m k b x u)
  rw [hr] at hn
  linarith only [he,tb,hz,hn]

theorem denom_eq {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b) (hx : 2 ≤ x) (hm : x < m) :
    denom m k b x u=1+rowG m k b x u-rowG m k b (x-1) u := by
  obtain ⟨hU,hV,hf⟩ := differences (m:=m) hk hb hx hm
  have eu := congrArg Complex.ofReal hU
  have ev := congrArg Complex.ofReal hV
  push_cast at eu ev
  unfold denom rowG hold
  linear_combination -eu+u*ev

end WastlundQueueDegreeOne
