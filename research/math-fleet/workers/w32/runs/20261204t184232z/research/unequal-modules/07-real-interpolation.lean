namespace Fleet661

/-- The four finite construction estimates imply the rescaled analytic bound. -/
theorem unequal_palette_interpolation_real
    {C ε H M n X lognRoot logXRoot : ℝ}
    (hC : 0 ≤ C) (hε : 0 < ε) (hH : 0 < H)
    (hM : 0 ≤ M) (hn : 0 ≤ n) (hX : 0 ≤ X)
    (hlogn : 0 < lognRoot) (hlogX : 0 < logXRoot)
    (hlogs : lognRoot ≤ 2 * logXRoot)
    (hsize : H * X ≤ 8 * M * n)
    (hratio : 16 * (C + 1) * M ≤ ε * H) :
    C * (X / logXRoot) ≤ ε * (n / lognRoot) := by
  have hsize' := mul_le_mul_of_nonneg_left hsize
    (show 0 ≤ 2 * C by positivity)
  have hratio' := mul_le_mul_of_nonneg_right hratio hn
  have hCX : 2 * C * X ≤ ε * n := by
    by_contra! hbad
    have hstrict := mul_lt_mul_of_pos_left hbad hH
    have hMn := mul_nonneg hM hn
    have hεn := mul_nonneg hε.le hn
    nlinarith only [hsize', hratio', hstrict, hMn, hεn]
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ hlogX hlogn).mpr
  calc
    C * X * lognRoot ≤ C * X * (2 * logXRoot) :=
      mul_le_mul_of_nonneg_left hlogs (mul_nonneg hC hX)
    _ = (2 * C * X) * logXRoot := by ring
    _ ≤ (ε * n) * logXRoot := mul_le_mul_of_nonneg_right hCX hlogX.le

lemma unequal_palette_real_ratio_budget {C ε H M : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hratio : 16 * (C + 1) / ε < H / M) :
    16 * (C + 1) * M ≤ ε * H := by
  have h := (div_lt_div_iff₀ hε hM).mp hratio
  simpa only [mul_comm H ε] using h.le

end Fleet661
