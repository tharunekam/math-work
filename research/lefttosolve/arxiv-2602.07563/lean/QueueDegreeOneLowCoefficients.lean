import QueueDegreeOneCoefficients

noncomputable section
namespace WastlundQueueDegreeOne

def window (m x : ℝ) := 1/((m-x)*(m-x+1))
def recoil (b x : ℝ) := b*(b+1)/((b+x)*(b+x-1))
def multiplier (m k b : ℝ) := m*(k+b)/(k*(m+b))
def du (m x : ℝ) := m*(m-1)*window m x
def dv (m k b x : ℝ) := multiplier m k b*(du m x-recoil b x)
def forcing (m x : ℝ) := m^2*window m x

theorem differences {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hx : 2 ≤ x) (hm : x < m) :
    weight m x-weight m (x-1)=du m x ∧
    weight m x*mark k b x-weight m (x-1)*mark k b (x-1)=dv m k b x ∧
    k*(drive m k x-drive m k (x-1))=forcing m x := by
  have h0 : m+b ≠ 0 := by linarith
  have h1 : m-x ≠ 0 := by linarith
  have h2 : m-x+1 ≠ 0 := by linarith
  have h3 : m-(x-1) ≠ 0 := by linarith
  have h4 : b+x ≠ 0 := by linarith
  have h5 : b+x-1 ≠ 0 := by linarith
  have h6 : b+(x-1) ≠ 0 := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [weight_step hx hm]
    unfold du window
    ring
  · unfold weight mark dv multiplier du window recoil
    field_simp [hk.ne',h0,h1,h2,h3,h4,h5,h6] <;> ring
  · rw [drive_step hk hm]
    unfold forcing window
    field_simp [hk.ne',h1,h2] <;> ring

theorem window_pos {m x : ℝ} (hm : x < m) : 0 < window m x := by
  unfold window
  exact one_div_pos.mpr (mul_pos (sub_pos.mpr hm) (by linarith))

theorem window_step {m x : ℝ} (hm : x < m) : window m (x-1) ≤ window m x := by
  unfold window
  apply one_div_le_one_div_of_le (mul_pos (sub_pos.mpr hm) (by linarith))
  nlinarith only [sub_pos.mpr hm]

theorem recoil_bounds {b x : ℝ} (hb : 0 ≤ b) (hx : 2 ≤ x) : 0 ≤ recoil b x ∧ recoil b x ≤ 1 := by
  have h0 : 0 ≤ b*(b+1) := by positivity
  have hp : 0 < (b+x)*(b+x-1) := mul_pos (by linarith) (by linarith)
  refine ⟨div_nonneg h0 hp.le,(div_le_one hp).mpr ?_⟩
  nlinarith only [mul_nonneg (show 0 ≤ 2*b+x by linarith) (show 0 ≤ x-1 by linarith)]

theorem recoil_step {b x : ℝ} (hb : 0 ≤ b) (hx : 3 ≤ x) : recoil b x ≤ recoil b (x-1) := by
  unfold recoil
  apply div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (by linarith))
  nlinarith only [hb,hx]

theorem multiplier_bounds {m k b : ℝ} (hk : 0 < k) (hm : 0 < m) (hb : 0 ≤ b) (hb' : b ≤ k) :
    0 ≤ multiplier m k b ∧ multiplier m k b ≤ 2 := by
  unfold multiplier
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr hb'),mul_nonneg hk.le hb]

theorem low_coeff_bounds {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (hx : 2 ≤ x) (hm : 30*x ≤ m) :
    0 ≤ forcing m x ∧ forcing m x ≤ 2 ∧ 0 ≤ du m x ∧ du m x ≤ 2 ∧
    0 ≤ dv m k b x ∧ dv m k b x ≤ 3 := by
  have hp : 0 < m-x := by linarith
  have hq : 0 < m-x+1 := by linarith
  have hw := (window_pos (by linarith : x < m)).le
  obtain ⟨hr,hr1⟩ := recoil_bounds hb hx
  obtain ⟨hc,hc2⟩ := multiplier_bounds (m:=m) hk (by linarith) hb hb'
  have hf : forcing m x ≤ 3/2 := by
    unfold forcing window
    rw [mul_one_div]
    apply (div_le_iff₀ (mul_pos hp hq)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ m-6*x by linarith) (show 0 ≤ m by linarith),
      sq_nonneg x,hp.le]
  have huf : du m x ≤ forcing m x := by
    unfold du forcing
    exact mul_le_mul_of_nonneg_right (by nlinarith only [show 0 ≤ m by linarith]) hw
  have hu1 : 1 ≤ du m x := by
    unfold du window
    rw [mul_one_div]
    apply (le_div_iff₀ (mul_pos hp hq)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ 2*m-x by linarith)]
  have hd : 0 ≤ du m x-recoil b x := by linarith
  refine ⟨mul_nonneg (sq_nonneg _) hw,by linarith,by linarith,by linarith,mul_nonneg hc hd,?_⟩
  unfold dv
  have hi := mul_le_mul hc2 (by linarith : du m x-recoil b x ≤ 3/2) hd (by norm_num)
  linarith only [hi]

theorem low_coeff_step {m k b x : ℝ} (hk : 0 < k) (hb : 0 ≤ b) (hb' : b ≤ k)
    (hx : 3 ≤ x) (hm : x < m) :
    forcing m (x-1) ≤ forcing m x ∧ du m (x-1) ≤ du m x ∧ dv m k b (x-1) ≤ dv m k b x := by
  have hw := window_step hm
  have hf := mul_le_mul_of_nonneg_left hw (sq_nonneg m)
  have hU := mul_le_mul_of_nonneg_left hw (mul_nonneg (by linarith : 0 ≤ m) (by linarith : 0 ≤ m-1))
  have hu : du m (x-1) ≤ du m x := hU
  refine ⟨hf,hu,?_⟩
  exact mul_le_mul_of_nonneg_left (sub_le_sub hu (recoil_step hb hx))
    (multiplier_bounds (m:=m) hk (by linarith) hb hb').1

end WastlundQueueDegreeOne
