import Mathlib

namespace W9061577.PrimeWindow

theorem excludes (p : ℕ) (j z r : ℤ) (hp : (p : ℤ) ∣ j)
    (hn : ∀ w : ZMod p, w^3-w ≠ 210768) :
    z^3-z+6*j*r^2 ≠ 210768-2*j^3+2*j := by
  intro h
  have hd : j ∣ z^3-z-210768 := by
    refine ⟨2-2*j^2-6*r^2, ?_⟩
    linear_combination h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (z^3-z-210768) p).mpr (dvd_trans hp hd)
  push_cast at hz
  exact hn (z : ZMod p) (sub_eq_zero.mp hz)

theorem no5 : ∀ w : ZMod 5, w^3-w ≠ 210768 := by decide +kernel
theorem no17 : ∀ w : ZMod 17, w^3-w ≠ 210768 := by decide +kernel

theorem four_midpoints (j z r : ℤ) (hj : j=289 ∨ j=(-289) ∨ j=290 ∨ j=(-290)) :
    z^3-z+6*j*r^2 ≠ 210768-2*j^3+2*j := by
  rcases hj with h | h | h | h <;> subst j
  · exact excludes 17 _ z r (by norm_num) no17
  · exact excludes 17 _ z r (by norm_num) no17
  · exact excludes 5 _ z r (by norm_num) no5
  · exact excludes 5 _ z r (by norm_num) no5

end W9061577.PrimeWindow
