import Elementary
import Thue82

namespace Mordell82

private theorem cube_im (a b : ℤ) :
    ((⟨a, b⟩ : Zsqrtd 82) ^ 3).im = 3 * a ^ 2 * b + 82 * b ^ 3 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul] <;> ring

private theorem cube_re (a b : ℤ) :
    ((⟨a, b⟩ : Zsqrtd 82) ^ 3).re = a ^ 3 + 246 * a * b ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.im_mul, Zsqrtd.re_mul] <;> ring

theorem exclude_unit_cubes (x y : ℕ) (h : x ^ 2 = y ^ 3 + 82) (z : Zsqrtd (82 : ℤ))
    (hw : (⟨x, 1⟩ : Zsqrtd 82) = z ^ 3 ∨
      (⟨x, 1⟩ : Zsqrtd 82) = (⟨9, 1⟩ : Zsqrtd 82) * z ^ 3 ∨
      (⟨x, 1⟩ : Zsqrtd 82) = (⟨-9, 1⟩ : Zsqrtd 82) * z ^ 3) : False := by
  obtain ⟨a, b⟩ := z
  rcases hw with hw | hw | hw
  · have hi := congrArg (fun w : Zsqrtd 82 => w.im) hw
    exact unweighted_cube a b (by simpa only [cube_im] using hi.symm)
  · have hi := congrArg (fun w : Zsqrtd 82 => w.im) hw
    have hr := congrArg (fun w : Zsqrtd 82 => w.re) hw
    change (1 : ℤ) = _ at hi
    rw [Zsqrtd.im_mul, cube_im, cube_re] at hi
    have ht : thue (a + 9 * b) b = 1 := by
      rw [← positive_unit_coefficient]
      nlinarith only [hi]
    obtain ⟨hu, hv⟩ := thue_unique _ _ ht
    have ha : a = 1 := by omega
    have hx : (x : ℤ) = 9 := by
      simpa [Zsqrtd.re_mul, cube_re, cube_im, ha, hv] using hr
    have hx' : x = 9 := by exact_mod_cast hx
    subst x
    norm_num at h <;> omega
  · have hi := congrArg (fun w : Zsqrtd 82 => w.im) hw
    have hr := congrArg (fun w : Zsqrtd 82 => w.re) hw
    change (1 : ℤ) = _ at hi
    rw [Zsqrtd.im_mul, cube_im, cube_re] at hi
    have ht : thue (a - 9 * b) (-b) = 1 := by
      rw [← negative_unit_coefficient]
      nlinarith only [hi]
    obtain ⟨hu, hv⟩ := thue_unique _ _ ht
    have hb : b = 0 := by omega
    have ha : a = 1 := by omega
    have hx : (x : ℤ) = -9 := by
      simpa [Zsqrtd.re_mul, cube_re, cube_im, ha, hb] using hr
    omega

end Mordell82

#print axioms Mordell82.exclude_unit_cubes
