import QueueDegreeOneStep

noncomputable section
namespace WastlundQueueDegreeOne

/-- The second parameter is the excess of the shorter board dimension over rank. -/
def mark (k b x : ℝ) := (k+b)*x/(k*(b+x))
def weight (m x : ℝ) := m*(x-1)/(m-x)
def drive (m k x : ℝ) := m*x/(k*(m-x))
def rowG (m k b x : ℝ) (u : ℂ) := hold (weight m x) (mark k b x) u

theorem mark_bounds {k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 0 < x) (hxk : x ≤ k) :
    0 ≤ mark k b x ∧ mark k b x ≤ 1 := by
  unfold mark
  refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
  nlinarith only [mul_nonneg hb (sub_nonneg.mpr hxk)]

theorem weight_bounds {m x : ℝ} (hx : 1 ≤ x) (hm : 3*x ≤ m) :
    x-1 ≤ weight m x ∧ weight m x ≤ 3*(x-1)/2 := by
  have hp : 0 < m-x := by linarith
  unfold weight
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x by linarith)]
  · apply (div_le_iff₀ hp).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hm)]

theorem weight_step {m x : ℝ} (hx : 2 ≤ x) (hm : x < m) :
    weight m x-weight m (x-1)=m*(m-1)/((m-x)*(m-x+1)) := by
  unfold weight
  field_simp [show m-x ≠ 0 by linarith,show m-(x-1) ≠ 0 by linarith,show m-x+1 ≠ 0 by linarith]
  <;> ring

theorem drive_step {m k x : ℝ} (hk : 0 < k) (hxm : x < m) :
    drive m k x-drive m k (x-1)=m^2/(k*(m-x)*(m-x+1)) := by
  unfold drive
  field_simp [hk.ne',show m-x ≠ 0 by linarith,show m-(x-1) ≠ 0 by linarith,show m-x+1 ≠ 0 by linarith]
  <;> ring

theorem drive_step_bounds {m k x : ℝ} (hk : 0 < k) (hx : 1 ≤ x) (hm : 30*x ≤ m) :
    0 ≤ drive m k x-drive m k (x-1) ∧ drive m k x-drive m k (x-1) ≤ 2/k := by
  have hp : 0 < m-x := by linarith
  have hq : 0 < m-x+1 := by linarith
  rw [drive_step hk (by linarith)]
  refine ⟨by positivity, (div_le_div_iff₀ (mul_pos (mul_pos hk hp) hq) hk).mpr ?_⟩
  have h : m^2 ≤ 2*(m-x)*(m-x+1) := by
    nlinarith only [mul_nonneg (show 0 ≤ m-4*x by linarith) (show 0 ≤ m by linarith),
      sq_nonneg x, hp.le]
  nlinarith only [mul_le_mul_of_nonneg_right h hk.le]

/-- Sorting the board is used precisely at m ≥ b+x in the disk comparison. -/
theorem sorted_transfer {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : 0 ≤ b)
    (hx : 2 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hsort : b+k ≤ m) (hu : ‖u‖ ≤ 1) :
    ‖rowG m k b (x-1) u/(1+rowG m k b x u)‖ ≤ 1-1/(3*x) := by
  have hx0 : 0 < x := by linarith
  have hxp : 0 < x-1 := by linarith
  have hp : 0 < m-x := by linarith
  have hq : 0 < b+(x-1) := by linarith
  have hr : 0 < b+x := by linarith
  obtain ⟨ha,ha1⟩ := mark_bounds hk hb hxp (by linarith : x-1 ≤ k)
  obtain ⟨hd,hd1⟩ := mark_bounds hk hb hx0 hxk
  obtain ⟨ht,hsize⟩ := weight_bounds (by linarith : 1 ≤ x) (by linarith : 3*x ≤ m)
  have hs : 0 ≤ weight m (x-1) := by
    apply le_trans (by linarith : 0 ≤ x-1-1)
    exact (weight_bounds (by linarith) (by linarith)).1
  have hst : weight m (x-1) ≤ weight m x := by
    apply sub_nonneg.mp
    rw [weight_step hx (by linarith)]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hp.le (by linarith))
  have had : mark k b (x-1) ≤ mark k b x := by
    unfold mark
    apply (div_le_div_iff₀ (mul_pos hk hq) (mul_pos hk hr)).mpr
    nlinarith only [mul_nonneg (mul_nonneg hk.le (show 0 ≤ k+b by linarith)) hb]
  have hgap : (1+weight m x)*mark k b (x-1)-weight m x*mark k b x =
      x*(x-1)*(k+b)*(m-(b+x))/((m-x)*k*(b+(x-1))*(b+x)) := by
    unfold weight mark
    field_simp [hp.ne',hk.ne',hq.ne',hr.ne'] <;> ring
  have hsrt : weight m x*mark k b x ≤ (1+weight m x)*mark k b (x-1) := by
    apply sub_nonneg.mp
    rw [hgap]
    have hn : 0 ≤ m-(b+x) := by linarith
    positivity
  apply transfer_bound _ _ _ _ _ _ hs hst ha had hd1 hx0 hsrt _ hu
  have he := mul_le_mul_of_nonneg_left (by linarith only [hd1] : 1+mark k b x ≤ 2)
    (hs.trans hst)
  linarith only [he,hsize]

theorem high_lower {m k b x : ℝ} (u : ℂ) (hk : 0 < k) (hb : k ≤ b)
    (hx : 1 ≤ x) (hxk : x ≤ k) (hm : 30*k ≤ m) (hu : ‖u‖ ≤ 1) :
    1+(x-1)*((k-x)/(2*k)) ≤ ‖1+rowG m k b x u‖ := by
  have hb0 : 0 < b := hk.trans_le hb
  have hx0 : 0 < x := by linarith
  have hp : 0 < k*(b+x) := by positivity
  have he : (k-x)/(2*k) ≤ 1-mark k b x := by
    have hid : 1-mark k b x=b*(k-x)/(k*(b+x)) := by
      unfold mark
      field_simp [hk.ne',show b+x ≠ 0 by linarith] <;> ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity) hp).mpr
    nlinarith only [mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr hxk)) (show 0 ≤ b-x by linarith)]
  have hwt := (weight_bounds hx (by linarith : 3*x ≤ m)).1
  obtain ⟨ha,ha1⟩ := mark_bounds hk (by linarith : 0 ≤ b) (by linarith : 0 < x) hxk
  have ht : 0 ≤ weight m x := by linarith only [hwt,hx]
  have hmul := mul_le_mul hwt he (div_nonneg (sub_nonneg.mpr hxk) (by positivity)) ht
  exact (by linarith only [hmul] : 1+(x-1)*((k-x)/(2*k)) ≤ 
    1+weight m x*(1-mark k b x)).trans (lower_hold _ _ u ht ha hu)

end WastlundQueueDegreeOne
