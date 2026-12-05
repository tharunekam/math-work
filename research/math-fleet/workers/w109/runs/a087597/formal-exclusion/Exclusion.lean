import OneDigit

/-!
An effective obstruction for a triangular number carrying a decimal zero suffix.
W53 previously noted finiteness for each fixed output core. Here we derive an
explicit inequality and exclude the entire near-match family at every width.
-/

namespace A087597.W109.OneDigit

open OMA.S_oeis_a087597

/-- Every positive multiple of eighteen by a square lies strictly between
two successive triangular numbers, with indices 6*t-1 and 6*t. -/
theorem eighteen_square_not_triangular {t : ℕ} (ht : 0 < t) :
    ¬ IsTriangular (18*t^2) := by
  rintro ⟨m, hm⟩
  by_cases hl : m < 6*t
  · have b : m*(m+1) < 36*t^2 := calc
      m*(m+1) ≤ m*(6*t) := Nat.mul_le_mul_left _ (by omega)
      _ < (6*t)*(6*t) := Nat.mul_lt_mul_of_pos_right hl (by omega)
      _ = 36*t^2 := by ring
    omega
  · have b : 36*t^2+2 ≤ m*(m+1) := calc
      36*t^2+2 ≤ (6*t)*(6*t+1) := by nlinarith
      _ ≤ m*(m+1) := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem even_output_not_triangular {r : ℕ} (hr : 0 < r) :
    ¬ IsTriangular (a040115 (index (2*r)*(index (2*r)+1)/2)) := by
  rw [triangular_difference (by omega : 0 < 2*r), Nat.mul_comm 2 r, pow_mul]
  exact eighteen_square_not_triangular (by positivity)

/-- If c*10^k is positive and triangular, its fixed coefficient c must be large
enough for one of the two consecutive index factors to contain the whole 5^k. -/
theorem trailing_coefficient_bound {c k : ℕ} (hc : 0 < c)
    (h : IsTriangular (c*10^k)) : 5^k ≤ 2*c*2^k + 1 := by
  obtain ⟨n, hn⟩ := h
  have het := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one n)
  have hten : (10:ℕ)^k = 2^k * 5^k := by simpa using (mul_pow (2:ℕ) 5 k)
  have hvalue : n*(n+1) = (2*c*2^k) * 5^k := by
    rw [← het, ← hn, hten]
    ring
  have hd : 5^k ∣ n*(n+1) := ⟨2*c*2^k, hvalue.trans (Nat.mul_comm _ _)⟩
  have hp : Prime (5:ℕ) := Nat.prime_iff.mp (by decide)
  have side : 5^k ∣ n ∨ 5^k ∣ n+1 := by
    by_cases ha : 5 ∣ n
    · exact Or.inl (hp.pow_dvd_of_dvd_mul_right k (by omega) hd)
    · exact Or.inr (hp.pow_dvd_of_dvd_mul_left k ha hd)
  have hpositive : 0 < n*(n+1) := by rw [hvalue]; positivity
  have hnpos : 0 < n := by
    by_contra! hh
    have hz : n = 0 := by omega
    simp [hz] at hpositive
  have hb : 5^k ≤ n+1 := by
    rcases side with hs | hs
    · have := Nat.le_of_dvd hnpos hs
      omega
    · exact Nat.le_of_dvd (by omega) hs
  by_contra! hx
  have hcoef : 2*c*2^k < n := by omega
  have hlt : (2*c*2^k) * 5^k < n*(n+1) := calc
    _ < n*5^k := Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
    _ ≤ n*(n+1) := Nat.mul_le_mul_left n hb
  omega

private theorem powers_separate (t : ℕ) : 36*2^(t+4)+1 < 5^(t+4) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+4 = (t+4)+1 by omega, pow_succ (2:ℕ) (t+4), pow_succ (5:ℕ) (t+4)]
    omega

private theorem between_triangles {v L : ℕ} (hlo : L*(L+1) < 2*v)
    (hhi : 2*v+1 < (L+1)*(L+2)) : ¬ IsTriangular v := by
  rintro ⟨n,hn⟩
  by_cases h : n ≤ L
  · have hprod : n*(n+1) ≤ L*(L+1) := Nat.mul_le_mul h (by omega)
    omega
  · have hprod : (L+1)*(L+2) ≤ n*(n+1) := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- No word consisting of 18 followed by k zeros is triangular. -/
theorem output_never_triangular (k : ℕ) : ¬ IsTriangular (18*10^k) := by
  by_cases hk : 4 ≤ k
  · intro ht
    have hb := trailing_coefficient_bound (by decide : 0 < 18) ht
    have hg := powers_separate (k-4)
    rw [Nat.sub_add_cancel hk] at hg
    omega
  · have hs : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hs with rfl | rfl | rfl | rfl
    · exact between_triangles (L:=5) (by decide) (by decide)
    · exact between_triangles (L:=18) (by decide) (by decide)
    · exact between_triangles (L:=59) (by decide) (by decide)
    · exact between_triangles (L:=189) (by decide) (by decide)

theorem word_outside_sequence {k : ℕ} (hk : 0 < k) : word k ∉ a087597Set := by
  rintro ⟨_, h⟩
  rw [word_difference hk] at h
  exact output_never_triangular k h

end A087597.W109.OneDigit
