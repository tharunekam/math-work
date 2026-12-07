import Mathlib

noncomputable section
namespace WastlundQueueUpperEnvelope

def alpha (m n k i d : ℝ) := m*n*(i-d)/(k*(n-k+i)*(m-d))
def rowTop (n k i : ℝ) := n*i/(k*(n-k+i))
def deathTop (m k d : ℝ) := m*(k-d)/(k*(m-d))

theorem row_gap {m n k i d : ℝ} (hk : k ≠ 0) (hn : n-k+i ≠ 0) (hm : m-d ≠ 0) :
    rowTop n k i - alpha m n k i d = n*d*(m-i)/(k*(n-k+i)*(m-d)) := by
  unfold rowTop alpha
  field_simp [hk,hn,hm] <;> ring

theorem death_gap {m n k i d : ℝ} (hk : k ≠ 0) (hn : n-k+i ≠ 0) (hm : m-d ≠ 0) :
    deathTop m k d - alpha m n k i d = m*(k-i)*(n-k+d)/(k*(n-k+i)*(m-d)) := by
  unfold deathTop alpha
  field_simp [hk,hn,hm] <;> ring

theorem bounds {m n k i d : ℝ} (hd : 0 ≤ d) (hi : d < i) (hk : i ≤ k) (hm : k ≤ m)
    (hn : k ≤ n) : 0 ≤ alpha m n k i d ∧ alpha m n k i d ≤ rowTop n k i ∧
      alpha m n k i d ≤ deathTop m k d ∧ rowTop n k i ≤ 1 ∧ deathTop m k d ≤ 1 := by
  have hip : 0 < i := hd.trans_lt hi
  have hkp : 0 < k := hip.trans_le hk
  have hmp : 0 ≤ m := (hkp.trans_le hm).le
  have hnp : 0 ≤ n := (hkp.trans_le hn).le
  have hpos : 0 < n-k+i := add_pos_of_nonneg_of_pos (sub_nonneg.mpr hn) hip
  have hmpos : 0 < m-d := sub_pos.mpr ((hi.trans_le hk).trans_le hm)
  have hr := row_gap (m:=m) (d:=d) hkp.ne' hpos.ne' hmpos.ne'
  have he := death_gap (n:=n) (i:=i) hkp.ne' hpos.ne' hmpos.ne'
  refine ⟨?_, sub_nonneg.mp ?_, sub_nonneg.mp ?_, ?_, ?_⟩
  · unfold alpha
    exact div_nonneg (mul_nonneg (mul_nonneg hmp hnp) (sub_nonneg.mpr hi.le))
      (mul_pos (mul_pos hkp hpos) hmpos).le
  · rw [hr]
    exact div_nonneg (mul_nonneg (mul_nonneg hnp hd) (sub_nonneg.mpr (hk.trans hm)))
      (mul_pos (mul_pos hkp hpos) hmpos).le
  · rw [he]
    exact div_nonneg (mul_nonneg (mul_nonneg hmp (sub_nonneg.mpr hk))
      (add_nonneg (sub_nonneg.mpr hn) hd)) (mul_pos (mul_pos hkp hpos) hmpos).le
  · unfold rowTop
    apply (div_le_iff₀ (mul_pos hkp hpos)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hn)]
  · unfold deathTop
    apply (div_le_iff₀ (mul_pos hkp hmpos)).2
    nlinarith only [mul_nonneg hd (sub_nonneg.mpr hm)]

theorem dual_split {a r : ℝ} (ha : a < 1) (t : ℂ) (ht : 1+(1-(a:ℂ))*t ≠ 0) :
    (1+(1-(r:ℂ))*t)/(1+(1-(a:ℂ))*t) =
    ((((1-r)/(1-a):ℝ):ℂ)) + (((r-a)/(1-a):ℝ):ℂ)/(1+(1-(a:ℂ))*t) := by
  have hd : 1-(a:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt ha))
  push_cast
  apply (div_eq_iff ht).2
  rw [add_mul, div_mul_cancel₀ _ ht, div_mul_eq_mul_div, ← add_div]
  apply (eq_div_iff hd).2
  ring

end WastlundQueueUpperEnvelope
