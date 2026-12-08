import Mathlib

namespace Erdos132.EighteenClebsch

theorem orbit_cutoff : ∀ n : Fin 18, 5 ≤ n.val →
    n.val ^ 2 + 8 * n.val < 24 * (n.val + 1) := by decide

theorem split_eighteen : 17 ^ 2 + 1 + 8 * 18 < 24 * (18 + 1) := by decide

theorem eight_doubles {t : ℕ} (h : 8 * 57 ≤ 18 ^ 2 + 4 * 18 + 8 * t) :
    8 ≤ t := by omega

theorem bisector_heights (r s u v : ℝ) (hr : u ^ 2 = r - 1 / 4)
    (hs : v ^ 2 = s - 1 / 4) (hue : r + s = 1) (diameter : u + v = 1) :
    r = 1 / 2 ∧ s = 1 / 2 := by
  have sum_sq : (u + v) ^ 2 = 1 := by rw [diameter]; norm_num
  have diff : (u - v) ^ 2 = 0 := by nlinarith
  have uv : u = v := by
    have q : (u - v) * (u - v) = 0 := by simpa only [pow_two] using diff
    rcases mul_eq_zero.mp q with e | e <;> exact sub_eq_zero.mp e
  have half : u = 1 / 2 := by linarith
  constructor <;> nlinarith

#print axioms orbit_cutoff
#print axioms split_eighteen
#print axioms eight_doubles
#print axioms bisector_heights
end Erdos132.EighteenClebsch
