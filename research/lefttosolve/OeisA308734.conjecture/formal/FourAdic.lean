import FormalConjectures.OEIS.«308734»
import Mathlib

/-! # Descent by four for Sun's restricted four-square predicate

A representation of a multiple of four either descends or has four odd roots.
For multiples of eight the odd alternative is impossible.
-/

namespace A308734Research

open OeisA308734

/-- The all-odd alternative in a representation of a multiple of four. -/
def OddBranch (n : ℕ) : Prop :=
  ∃ b d x y : ℕ, Odd x ∧ Odd y ∧
    4 * n = (3 ^ b) ^ 2 + (5 ^ d) ^ 2 + x ^ 2 + y ^ 2

private theorem halves (x : ℕ) : ∃ k : ℕ, x = 2 * k ∨ x = 2 * k + 1 :=
  ⟨x / 2, by omega⟩

private theorem square_mod_four (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  obtain ⟨k, hk | hk⟩ := halves x <;> rw [hk] <;> ring_nf <;> omega

private theorem odd_square_mod_eight {x : ℕ} (hx : Odd x) : x ^ 2 % 8 = 1 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨k, hk | hk⟩ := halves u <;> rw [hu, hk] <;> ring_nf <;> omega

private theorem four_parities {n u v x y : ℕ}
    (h : 4 * n = u ^ 2 + v ^ 2 + x ^ 2 + y ^ 2) :
    (u % 2 = 0 ∧ v % 2 = 0 ∧ x % 2 = 0 ∧ y % 2 = 0) ∨
    (u % 2 = 1 ∧ v % 2 = 1 ∧ x % 2 = 1 ∧ y % 2 = 1) := by
  have hu := square_mod_four u
  have hv := square_mod_four v
  have hx := square_mod_four x
  have hy := square_mod_four y
  by_cases h0 : u % 2 = 0
  · left
    refine ⟨h0, ?_, ?_, ?_⟩ <;> omega
  · right
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private theorem halve_smooth {p a b : ℕ} (hp : Odd p)
    (h : (2 ^ a * p ^ b) % 2 = 0) :
    ∃ a' : ℕ, 2 ^ a * p ^ b = 2 * (2 ^ a' * p ^ b) := by
  cases a with
  | zero =>
    obtain ⟨u, hu⟩ := (hp.pow : Odd (p ^ b))
    simp only [pow_zero, one_mul] at h
    omega
  | succ a => exact ⟨a, by ring⟩

private theorem odd_smooth_exponent {p a b : ℕ} (h : (2 ^ a * p ^ b) % 2 = 1) :
    a = 0 := by
  cases a with
  | zero => rfl
  | succ a =>
    have e : 2 ^ (a + 1) * p ^ b = 2 * (2 ^ a * p ^ b) := by ring
    rw [e] at h
    omega

/-- A representation of `4*n` either descends by halving every root or has
four odd roots. In the latter case the restricted roots have no factor 2. -/
theorem four_mul_iff (n : ℕ) : A (4 * n) ↔ A n ∨ OddBranch n := by
  constructor
  · rintro ⟨a, b, c, d, x, y, h⟩
    rcases four_parities h with ⟨hu, hv, hx, hy⟩ | ⟨hu, hv, hx, hy⟩
    · left
      obtain ⟨a', ha⟩ := halve_smooth (show Odd (3 : ℕ) by decide) hu
      obtain ⟨c', hc⟩ := halve_smooth (show Odd (5 : ℕ) by decide) hv
      obtain ⟨x', hx'⟩ : ∃ z : ℕ, x = 2 * z := ⟨x / 2, by omega⟩
      obtain ⟨y', hy'⟩ : ∃ z : ℕ, y = 2 * z := ⟨y / 2, by omega⟩
      refine ⟨a', b, c', d, x', y', ?_⟩
      have e : 4 * n = 4 * ((2 ^ a' * 3 ^ b) ^ 2 + (2 ^ c' * 5 ^ d) ^ 2 +
          x' ^ 2 + y' ^ 2) := by
        calc
          _ = _ := h
          _ = _ := by rw [ha, hc, hx', hy']; ring
      omega
    · right
      have ha := odd_smooth_exponent hu
      have hc := odd_smooth_exponent hv
      subst a
      subst c
      exact ⟨b, d, x, y, ⟨x / 2, by omega⟩, ⟨y / 2, by omega⟩, by simpa using h⟩
  · rintro (⟨a, b, c, d, x, y, rfl⟩ | ⟨b, d, x, y, _, _, h⟩)
    · exact ⟨a + 1, b, c + 1, d, 2 * x, 2 * y, by ring⟩
    · exact ⟨0, b, 0, d, x, y, by simpa using h⟩

/-- At multiples of eight the four odd roots are impossible. -/
theorem eight_mul_iff (m : ℕ) : A (8 * m) ↔ A (2 * m) := by
  rw [show 8 * m = 4 * (2 * m) by ring, four_mul_iff]
  apply or_iff_left
  rintro ⟨b, d, x, y, hx, hy, h⟩
  have h3 := odd_square_mod_eight ((show Odd (3 : ℕ) by decide).pow : Odd (3 ^ b))
  have h5 := odd_square_mod_eight ((show Odd (5 : ℕ) by decide).pow : Odd (5 ^ d))
  have hX := odd_square_mod_eight hx
  have hY := odd_square_mod_eight hy
  omega

/-- Once a factor of four is present, every subsequent power of four has
exactly the same representability. -/
theorem positive_four_power_iff (k n : ℕ) : A (4 ^ (k + 1) * n) ↔ A (4 * n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      A (4 ^ (k + 1 + 1) * n) ↔ A (2 * (2 * 4 ^ k * n)) := by
        rw [show 4 ^ (k + 1 + 1) * n = 8 * (2 * 4 ^ k * n) by ring, eight_mul_iff]
      _ ↔ A (4 * n) := by
        rwa [show 2 * (2 * 4 ^ k * n) = 4 ^ (k + 1) * n by ring]

/-- The primitive value 1 gives an actual exception to reversing the first
dilation. Every positive power of four still has a representation. -/
theorem power_of_four_boundary : (¬ A 1) ∧ ∀ k : ℕ, A (4 ^ (k + 1)) := by
  constructor
  · rintro ⟨a, b, c, d, x, y, h⟩
    have h₁ : 0 < (2 ^ a * 3 ^ b : ℕ) ^ 2 := by positivity
    have h₂ : 0 < (2 ^ c * 5 ^ d : ℕ) ^ 2 := by positivity
    omega
  · intro k
    have h := (positive_four_power_iff k 1).mpr (by simpa using OeisA308734.a_4)
    simpa using h

end A308734Research
