import FormalConjectures.ErdosProblems.«661»

namespace Fleet661

-- Elementary fragments of the complementary radial proof; staged, not compiled.
theorem complement_norm_difference (b c T V Ti Vi : ℤ) :
    (b*T-c*V)*(b*Ti)+c*V*(b*Ti-c*Vi) = b^2*T*Ti-c^2*V*Vi := by
  ring

theorem complement_same_slot_requires_equal (x y w v alpha beta : ℤ)
    (hab : alpha ≠ beta)
    (hw : x ≠ y → w = min x y)
    (hv : x ≠ y → v = min x y)
    (h : v = w+beta-alpha) : x = y := by
  by_contra hn
  have h1 := hw hn
  have h2 := hv hn
  omega

theorem complement_opposite_slot_exclusion (x w v e alpha beta : ℤ)
    (hx : v = x) (hw : x ≤ w) (ha : alpha < e) (hb : 0 ≤ beta)
    (h : v = e+w+beta-alpha) : False := by
  omega

theorem complement_bisector_identity (ax ay bx by cx cy : ℝ) :
    (ax-bx)^2+(ay-by)^2-((ax-cx)^2+(ay-cy)^2) =
      bx^2+by^2-cx^2-cy^2-2*(ax*(bx-cx)+ay*(by-cy)) := by
  ring

theorem complement_collision_identity (a b c t : ℝ)
    (h : 2*a*(b-c*t) = b^2-c^2) :
    (a-b)^2 = a^2+c^2-2*a*c*t := by
  nlinarith only [h]

theorem complement_energy_half (n K : ℝ) (hn : 0 < n)
    (hK : 0 ≤ K) (h : n^2 ≤ K*(2*n-1)) : n < 2*K := by
  by_contra hnK
  have hle : 2*K ≤ n := le_of_not_gt hnK
  have hm := mul_le_mul_of_nonneg_right hle (le_of_lt hn)
  have hk : 0 < K := by
    by_contra hk
    have hz : K = 0 := le_antisymm (le_of_not_gt hk) hK
    rw [hz, zero_mul] at h
    have hn2 : 0 < n^2 := by positivity
    linarith only [h, hn2]
  nlinarith only [h, hm, hk]

end Fleet661
