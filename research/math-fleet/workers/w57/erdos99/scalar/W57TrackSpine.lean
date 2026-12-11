import Mathlib

namespace W57.TrackSpine

def Good (M a b : ℝ) : Prop :=
  (a < -M ∧ M < b) ∨ (b < -M ∧ M < a)

theorem outside_left_forces_good (M a b : ℝ) (hM : 0 ≤ M)
    (hs : |a + b| ≤ 2 * M) (ha : 3 * M < |a|) : Good M a b := by
  rcases abs_le.mp hs with ⟨hl, hu⟩
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    exact Or.inr ⟨by linarith, by linarith⟩
  · rw [abs_of_nonpos h] at ha
    exact Or.inl ⟨by linarith, by linarith⟩

theorem bad_endpoints_in_slab (M a b : ℝ) (hM : 0 ≤ M)
    (hs : |a + b| ≤ 2 * M) (hbad : ¬ Good M a b) :
    |a| ≤ 3 * M ∧ |b| ≤ 3 * M := by
  constructor
  · by_contra h
    exact hbad (outside_left_forces_good M a b hM hs (lt_of_not_ge h))
  · by_contra h
    have hs' : |b + a| ≤ 2 * M := by simpa [add_comm] using hs
    have hg := outside_left_forces_good M b a hM hs' (lt_of_not_ge h)
    rcases hg with hg | hg
    · exact hbad (Or.inr hg)
    · exact hbad (Or.inl hg)

theorem slab_incident_projection (M a b : ℝ)
    (hs : |a + b| ≤ 2 * M) (ha : |a| ≤ 3 * M) :
    |b - a| ≤ 8 * M := by
  rcases abs_le.mp hs with ⟨hl, hu⟩
  rcases abs_le.mp ha with ⟨al, au⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem identical_displacement_unique (dx dy wx wy D : ℝ)
    (hw : wx^2 + wy^2 = D^2)
    (hp : (wx+dx)^2 + (wy+dy)^2 ≤ D^2)
    (hm : (wx-dx)^2 + (wy-dy)^2 ≤ D^2) :
    dx = 0 ∧ dy = 0 := by
  have h : dx^2 + dy^2 ≤ 0 := by nlinarith
  have hx : dx * dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
  have hy : dy * dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
  exact ⟨(mul_eq_zero.mp hx).elim id id, (mul_eq_zero.mp hy).elim id id⟩

def Extended (R : ℕ → ℕ → Prop) (b i j : ℕ) : Prop :=
  R i j ∨ (i = 1 ∧ j = b) ∨ (i = b ∧ j = 1)

theorem extreme_arc_extension (R : ℕ → ℕ → Prop) (b : ℕ) (hb : 1 ≤ b)
    (hr : ∀ i j, R i j → 1 ≤ i ∧ i ≤ b ∧ 1 ≤ j ∧ j ≤ b)
    (ha : ∀ i j k l, R i j → R k l → i < k → l ≤ j) :
    ∀ i j k l, Extended R b i j → Extended R b k l → i < k → l ≤ j := by
  have hRange : ∀ i j, Extended R b i j → 1 ≤ i ∧ i ≤ b ∧ 1 ≤ j ∧ j ≤ b := by
    intro i j hij
    rcases hij with h | ⟨hi,hj⟩ | ⟨hi,hj⟩
    · exact hr i j h
    · omega
    · omega
  intro i j k l hij hkl hik
  obtain ⟨hi1, hi2, hj1, hj2⟩ := hRange i j hij
  obtain ⟨hk1, hk2, hl1, hl2⟩ := hRange k l hkl
  rcases hij with hij | ⟨hi,hj⟩ | ⟨hi,hj⟩ <;>
    rcases hkl with hkl | ⟨hk,hl⟩ | ⟨hk,hl⟩ <;>
    first | exact ha i j k l hij hkl hik | omega

theorem retained_count (r B b k : ℕ) (h : r+1 ≤ b+B)
    (hk : 2*(b-1) ≤ k+1) (hb : 1≤b) : r ≤ (k+1)/2+B := by
  omega

end W57.TrackSpine
