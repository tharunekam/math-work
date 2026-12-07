import Mathlib

namespace FleetHelpers.OneSideBernstein

private noncomputable def bern2 (t x y z : ℝ) : ℝ :=
  (1-t)^2*x + 2*t*(1-t)*y + t^2*z

private noncomputable def bern3 (t x y z w : ℝ) : ℝ :=
  (1-t)^3*x + 3*t*(1-t)^2*y + 3*t^2*(1-t)*z + t^3*w

private theorem bern2_nonneg {t x y z : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ bern2 t x y z := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr h1
  unfold bern2
  positivity

private theorem bern3_nonneg {t x y z w : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ bern3 t x y z w := by
  have h : 0 ≤ 1-t := sub_nonneg.mpr h1
  unfold bern3
  positivity

noncomputable def chart (a b c d : ℝ) : ℝ :=
  let A := 1+a
  let K := 1+b
  let Y := 2*(1-b)*c
  let S := a*K*d
  let V := A*(3+K)+3-2*K-Y+S
  2*V^2+A^2*(K^2-6*K-12+9*Y-18*S)

private noncomputable def residual (a b c d : ℝ) : ℝ :=
  (bern3 a (bern2 b (bern2 c (bern2 d 504 504 504) (bern2 d 240 240 240) (bern2 d 168 168 168))
      (bern2 c (bern2 d 216 216 216) (bern2 d 132 132 132) (bern2 d 48 48 48))
      (bern2 c (bern2 d 0 0 0) (bern2 d 0 0 0) (bern2 d 0 0 0)))
      (bern2 b (bern2 c (bern2 d 872 880 888) (bern2 d 624 616 608) (bern2 d 568 544 520))
      (bern2 c (bern2 d 568 572 576) (bern2 d 476 464 452) (bern2 d 384 356 328))
      (bern2 c (bern2 d 320 304 288) (bern2 d 320 304 288) (bern2 d 320 304 288)))
      (bern2 b (bern2 c (bern2 d 1360 1296 1248) (bern2 d 1200 1104 1024) (bern2 d 1232 1104 992))
      (bern2 c (bern2 d 1088 984 912) (bern2 d 1024 888 784) (bern2 d 960 792 656))
      (bern2 c (bern2 d 880 720 624) (bern2 d 880 720 624) (bern2 d 880 720 624)))
      (bern2 b (bern2 c (bern2 d 1968 1536 1152) (bern2 d 1968 1488 1056) (bern2 d 2160 1632 1152))
      (bern2 c (bern2 d 1776 1128 576) (bern2 d 1776 1080 480) (bern2 d 1776 1032 384))
      (bern2 c (bern2 d 1680 816 144) (bern2 d 1680 816 144) (bern2 d 1680 816 144))))

set_option maxHeartbeats 4000000 in
theorem cube_lower (a b c d : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    12 ≤ chart a b c d := by
  have h : 0 ≤ residual a b c d := by
    unfold residual
    repeat' first
      | apply bern3_nonneg ha0 ha1
      | apply bern2_nonneg hb0 hb1
      | apply bern2_nonneg hc0 hc1
      | apply bern2_nonneg hd0 hd1
      | positivity
  have hid : 24 * chart a b c d - 288 = residual a b c d := by
    unfold chart residual bern3 bern2
    ring
  linarith only [h, hid]

theorem unit_interval_factor {value cap : ℝ} (h0 : 0 ≤ value) (h1 : value ≤ cap) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ value = cap*t := by
  by_cases h : cap = 0
  · exact ⟨0, le_rfl, by norm_num, by rw [h]; linarith⟩
  · have hp : 0 < cap := lt_of_le_of_ne (h0.trans h1) (Ne.symm h)
    refine ⟨value/cap, div_nonneg h0 hp.le, ?_, ?_⟩
    · apply (div_le_iff₀ hp).2
      simpa using h1
    · field_simp [h] <;> ring

theorem scalar_gap (A k y s : ℝ) (hA0 : 1 ≤ A) (hA1 : A ≤ 2)
    (hk0 : 1/3 ≤ k) (hk1 : k ≤ 2/3) (hy0 : 0 ≤ y) (hy1 : y ≤ 4/3-2*k)
    (hs0 : 0 ≤ s) (hs1 : s ≤ (A-1)*k) :
    12 ≤ 18*(A*(1+k)+1-2*k-y+s)^2 + A^2*(-12-18*k+27*y+9*k^2-54*s) := by
  obtain ⟨c,hc0,hc1,hy⟩ := unit_interval_factor hy0 hy1
  obtain ⟨d,hd0,hd1,hs⟩ := unit_interval_factor hs0 hs1
  calc
    (12 : ℝ) ≤ chart (A-1) (3*k-1) c d :=
      cube_lower _ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith)
        hc0 hc1 hd0 hd1
    _ = _ := by
      rw [hy,hs]
      unfold chart
      ring

theorem exclude_endpoint (A k y s : ℝ) (hA0 : 1 ≤ A) (hA1 : A ≤ 2)
    (hk0 : 1/3 ≤ k) (hk1 : k ≤ 2/3) (hy0 : 0 ≤ y) (hy1 : y ≤ 4/3-2*k)
    (hs0 : 0 ≤ s) (hs1 : s ≤ (A-1)*k) :
    1+k-1/3-3*y/2-k^2/2+3*s < (1+k+(1-2*k-y+s)/A)^2 := by
  have hg := scalar_gap A k y s hA0 hA1 hk0 hk1 hy0 hy1 hs0 hs1
  have hp : 0 < A := by linarith
  have hid : 18*A^2*((1+k+(1-2*k-y+s)/A)^2-(1+k-1/3-3*y/2-k^2/2+3*s)) =
      18*(A*(1+k)+1-2*k-y+s)^2 + A^2*(-12-18*k+27*y+9*k^2-54*s) := by
    field_simp [hp.ne'] <;> ring
  by_contra! h
  have hnon : 0 ≤ 18*A^2 := by positivity
  have hb := mul_nonpos_of_nonneg_of_nonpos hnon (sub_nonpos.mpr h)
  linarith only [hg,hid,hb]

end FleetHelpers.OneSideBernstein
