import Mathlib

namespace W9061561.SuffixTriangleLift

/-- The triangular number of even index `2 * b`. -/
def f (b : ℤ) : ℤ := 2 * b ^ 2 + b

def GoodDigit (d : ℕ) : Prop := d = 0 ∨ d = 1 ∨ d = 5 ∨ d = 6

private theorem lift_one (a x u v c r : ℤ)
    (hx : f x = a + 10 * r * c) (hi : (4 * x + 1) * u = 1 + 10 * v) :
    ∃ y v' c' : ℤ, f y = a + 10 * (10 * r) * c' ∧ (4 * y + 1) * u = 1 + 10 * v' := by
  refine ⟨x - 10 * r * u * c, v - 4 * r * u ^ 2 * c,
    -v * c + 2 * r * u ^ 2 * c ^ 2, ?_, ?_⟩
  · calc
      f (x - 10 * r * u * c) = f x - ((4 * x + 1) * u) * (10 * r * c) +
          2 * (10 * r * u * c) ^ 2 := by unfold f; ring
      _ = _ := by rw [hx, hi]; ring
  · calc
      (4 * (x - 10 * r * u * c) + 1) * u = (4 * x + 1) * u -
          40 * r * u ^ 2 * c := by ring
      _ = _ := by rw [hi]; ring

private theorem lifts (a x u v c : ℤ) (hx : f x = a + 10 * c)
    (hi : (4 * x + 1) * u = 1 + 10 * v) (k : ℕ) :
    ∃ y w e : ℤ, f y = a + 10 * 10 ^ k * e ∧ (4 * y + 1) * u = 1 + 10 * w := by
  induction k with
  | zero => exact ⟨x, v, c, by simpa using hx, hi⟩
  | succ k ih =>
    obtain ⟨z, w, e, h1, h2⟩ := ih
    obtain ⟨y, s, t, g1, g2⟩ := lift_one a z u w e (10 ^ k) h1 h2
    have hp : (10 : ℤ) ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ, mul_comm]
    exact ⟨y, s, t, by rw [hp]; exact g1, g2⟩

private theorem terminal (q : ℤ) (d : ℕ) (hd : GoodDigit d) :
    ∃ x u v c : ℤ, f x = (10 * q + d) + 10 * c ∧ (4 * x + 1) * u = 1 + 10 * v := by
  rcases hd with h | h | h | h <;> subst d
  · exact ⟨0, 1, 0, -q, by unfold f; push_cast; ring, by decide⟩
  · exact ⟨3, 7, 9, 2-q, by unfold f; push_cast; ring, by decide⟩
  · exact ⟨5, 1, 2, 5-q, by unfold f; push_cast; ring, by decide⟩
  · exact ⟨4, 3, 5, 3-q, by unfold f; push_cast; ring, by decide⟩

/-- The entire congruence class gives the requested decimal suffix. -/
theorem triangular_suffix_progression (q d : ℕ) (hd : GoodDigit d) (k : ℕ) :
    ∃ x : ℤ, ∀ t : ℤ, ∃ e : ℤ,
      f (x + (10 : ℤ) ^ (k + 1) * t) = (10 * (q : ℤ) + d) + 10 ^ (k + 1) * e := by
  obtain ⟨z, u, v, c, hz, hi⟩ := terminal q d hd
  obtain ⟨y, _, e, hy, _⟩ := lifts (10 * (q : ℤ) + d) z u v c hz hi k
  have hp : (10 : ℤ) ^ (k + 1) = 10 * 10 ^ k := by rw [pow_succ, mul_comm]
  rw [← hp] at hy
  refine ⟨y, fun t => ⟨e + t * (4 * y + 1) + 2 * 10 ^ (k + 1) * t ^ 2, ?_⟩⟩
  calc
    f (y + (10 : ℤ) ^ (k + 1) * t) = f y + 10 ^ (k + 1) *
        (t * (4 * y + 1) + 2 * 10 ^ (k + 1) * t ^ 2) := by unfold f; ring
    _ = _ := by rw [hy]; ring

theorem mirror_good (d : ℕ) (h : d < 10) (h2 : d ≠ 2) (h7 : d ≠ 7) :
    GoodDigit d ∨ GoodDigit (9-d) := by
  unfold GoodDigit
  omega

end W9061561.SuffixTriangleLift
