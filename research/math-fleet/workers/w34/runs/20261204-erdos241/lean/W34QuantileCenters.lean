import Mathlib

/-! # Stability of the symmetric quantile width and the shifted-correlation kernel -/

namespace W34QuantileCenters

noncomputable def width (Q : ℝ → ℝ) (t : ℝ) : ℝ := Q ((1+t)/2)-Q ((1-t)/2)

noncomputable def center (Q : ℝ → ℝ) (t : ℝ) : ℝ := (Q ((1+t)/2)+Q ((1-t)/2))/2

theorem mixed_center_bound {Q : ℝ → ℝ}
    (hQ : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → (v-u)^3 ≤ Q v-Q u)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |center Q t-center Q s| ≤
      ((width Q t-t^3)+(width Q s-s^3))/2+3*(t+s)*(t-s)^2/8 := by
  have h₁ := hQ ((1-s)/2) ((1+t)/2) (by linarith) (by linarith) (by linarith)
  have h₂ := hQ ((1-t)/2) ((1+s)/2) (by linarith) (by linarith) (by linarith)
  unfold center width
  exact abs_le.mpr ⟨by nlinarith only [h₁], by nlinarith only [h₂]⟩

theorem telescope_centers {C : ℝ → ℝ} {a d H : ℝ}
    {n : ℕ} (hd : 0 ≤ d) (hn : a+(n:ℝ)*d ≤ 1) (ha : 0 ≤ a)
    (hC : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → |C t-C s| ≤ H+3*(t-s)^2/4) :
    |C (a+(n:ℝ)*d)-C a| ≤ (n:ℝ)*(H+3*d^2/4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcast : ((n+1:ℕ):ℝ)=(n:ℝ)+1 := by simp
    rw [hcast] at hn ⊢
    have hprev : a+(n:ℝ)*d ≤ 1 := by linarith only [hd,hn]
    have hs : 0 ≤ a+(n:ℝ)*d := add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hd)
    have hle : a+(n:ℝ)*d ≤ a+((n:ℝ)+1)*d := by linarith only [hd]
    have hb := hC (a+(n:ℝ)*d) (a+((n:ℝ)+1)*d) hs hle hn
    have hsimp : a+((n:ℝ)+1)*d-(a+(n:ℝ)*d)=d := by ring
    rw [hsimp] at hb
    have htr := abs_add_le (C (a+((n:ℝ)+1)*d)-C (a+(n:ℝ)*d)) (C (a+(n:ℝ)*d)-C a)
    rw [sub_add_sub_cancel] at htr
    linarith only [htr,hb,ih hprev]

theorem uniform_center_bound {Q : ℝ → ℝ} {H : ℝ}
    (hQ : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 → (v-u)^3 ≤ Q v-Q u)
    (hH : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → width Q s-s^3 ≤ H)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {n : ℕ} (hn : 0 < n) :
    |center Q 1-center Q t| ≤ (n:ℝ)*H+3/(4*(n:ℝ)) := by
  let d := (1-t)/(n:ℝ)
  have hn' : (0:ℝ)<(n:ℝ) := by exact_mod_cast hn
  have hnd : (n:ℝ)*d=1-t := by dsimp [d]; field_simp [ne_of_gt hn']
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht') hn'.le
  have hC (s u : ℝ) (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ 1) :
      |center Q u-center Q s| ≤ H+3*(u-s)^2/4 := by
    have hc := mixed_center_bound hQ hs hsu hu
    have hmul := mul_nonneg (show 0 ≤ 2-(u+s) by linarith) (sq_nonneg (u-s))
    linarith only [hc,hH u (hs.trans hsu) hu,hH s hs (hsu.trans hu),hmul]
  have he : t+(n:ℝ)*d=1 := by linarith only [hnd]
  have hv := telescope_centers (n:=n) hd he.le ht hC
  rw [he] at hv
  apply hv.trans
  have hs : (1-t)^2 ≤ 1 := by nlinarith only [mul_nonneg ht (show 0 ≤ 2-t by linarith)]
  calc
    _ = (n:ℝ)*H+3*(1-t)^2/(4*(n:ℝ)) := by
      dsimp [d]
      field_simp [ne_of_gt hn'] <;> ring
    _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_right
      (by linarith only [hs] : 3*(1-t)^2 ≤ 3) (by positivity))

theorem kernel_chord_gain {r : ℝ} (hr : 0 ≤ r) (_hr' : r ≤ 1) :
    2/(2+r) ≤ 1-r/3-r*(1-r)/9 := by
  apply (div_le_iff₀ (show 0 < 2+r by linarith)).mpr
  nlinarith only [mul_nonneg hr (sq_nonneg (1-r))]

end W34QuantileCenters
