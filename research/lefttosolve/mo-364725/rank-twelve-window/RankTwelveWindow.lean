import Mathlib

namespace MO364725.Resume.RankTwelveWindow

theorem large_index_multiplier (t D g : ℕ)
    (hg : 0 < g) (hb : t * g ≤ D) (hlarge : D < 2*t) : g = 1 := by
  by_contra h
  have hg2 : 2 ≤ g := by omega
  have hm := Nat.mul_le_mul_left t hg2
  omega

theorem prime_to_six_through_sixteen (t : ℕ)
    (ht : 0 < t) (hb : t ≤ 16)
    (h2 : ¬ 2 ∣ t) (h3 : ¬ 3 ∣ t) :
    t = 1 ∨ t = 5 ∨ t = 7 ∨ t = 11 ∨ t = 13 := by
  interval_cases t <;> norm_num at *

theorem prime_to_six_factor_lower (t : ℕ) (ht : 1 < t)
    (h2 : ¬ 2 ∣ t) (h3 : ¬ 3 ∣ t) : 5 ≤ t := by
  by_contra h
  have hb : t ≤ 4 := by omega
  interval_cases t <;> norm_num at *

theorem five_pow_le_prod (l : List ℕ) (h : ∀ a ∈ l, 5 ≤ a) :
    5 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ b ∈ l, 5 ≤ b := fun b hb => h b (by simp [hb])
    have hh := Nat.mul_le_mul ha (ih hl)
    simpa [pow_succ, Nat.mul_comm] using hh

theorem no_two_nontrivial_factors (a b D : ℕ)
    (ha : 5 ≤ a) (hb : 5 ≤ b) (h : a*b ≤ D) (hD : D ≤ 16) : False := by
  have hh := Nat.mul_le_mul ha hb
  omega

theorem recover_row_chart {R S E : Type*}
    [Fintype S] [Fintype E] [DecidableEq S]
    (P : Matrix R S ℤ) (C : Matrix S E ℤ) (Q : Matrix E S ℤ)
    (h : C * Q = 1) : (P * C) * Q = P := by
  rw [Matrix.mul_assoc, h, Matrix.mul_one]

theorem normalized_maximal_minor {S : Type*} [Fintype S] [DecidableEq S]
    (P C : Matrix S S ℤ) (hC : C.det ≠ 0)
    (h : |(P*C).det| = |C.det|) : |P.det| = 1 := by
  rw [Matrix.det_mul, abs_mul] at h
  have h' : |P.det| * |C.det| = 1 * |C.det| := by simpa using h
  exact mul_right_cancel₀ (abs_ne_zero.mpr hC) h'

theorem composite_support_count (n h m : ℕ) (hm : m ≤ n) (hs : h ≤ n-m) : m ≤ n-h := by
  omega

end MO364725.Resume.RankTwelveWindow
