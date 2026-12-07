import Mathlib

namespace SunA154258.FibonacciTwoAdic

/-- Coefficients of the nth power of a root of X² = X + 1 in the basis (1,X). -/
private def frame : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => ((frame n).2, (frame n).1 + (frame n).2)

private def prod (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

private theorem frame_add (a b : ℕ) : frame (a + b) = prod (frame a) (frame b) := by
  induction b with
  | zero => simp [frame, prod]
  | succ b ih =>
    change ((frame (a + b)).2, (frame (a + b)).1 + (frame (a + b)).2) = _
    rw [ih]
    simp only [frame, prod, Prod.mk.injEq]
    constructor <;> ring

private theorem fib_coordinates (n : ℕ) :
    (frame n).2 = Nat.fib n ∧ (frame n).1 + (frame n).2 = Nat.fib (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change (frame n).1 + (frame n).2 = Nat.fib (n + 1) ∧
      (frame n).2 + ((frame n).1 + (frame n).2) = Nat.fib (n + 2)
    rw [ih.2, ih.1, Nat.fib_add_two]
    exact ⟨rfl, rfl⟩

private def Lift (H n : ℕ) : Prop :=
  ∃ A B : ℕ, frame n = (1 + 8 * H * (2 * A + 1), 16 * H * B)

private theorem twice {H n : ℕ} (hn : Lift H n) : Lift (2 * H) (n + n) := by
  obtain ⟨A, B, eq⟩ := hn
  refine ⟨A + 2 * H * (2 * A + 1)^2 + 8 * H * B^2,
    (1 + 8 * H * (2 * A + 1)) * B + 8 * H * B^2, ?_⟩
  rw [frame_add, eq]
  apply Prod.ext <;> dsimp [prod] <;> ring

private theorem dyadic_lift (e : ℕ) : Lift (2 ^ e) (12 * 2 ^ e) := by
  induction e with
  | zero =>
    refine ⟨5, 9, ?_⟩
    decide
  | succ e ih =>
    convert twice ih using 1 <;> rw [pow_succ] <;> ring

private theorem odd_multiple {H n : ℕ} (h : Lift H n) (j : ℕ) :
    Lift H (n * (2 * j + 1)) := by
  obtain ⟨C, D, two⟩ := twice h
  induction j with
  | zero => simpa using h
  | succ j ih =>
    obtain ⟨A, B, eq⟩ := ih
    refine ⟨A + (2 * C + 1) * (1 + 8 * H * (2 * A + 1)) + 32 * H * B * D,
      2 * (1 + 8 * H * (2 * A + 1)) * D + B * (1 + 16 * H * (2 * C + 1)) +
        32 * H * B * D, ?_⟩
    rw [show n * (2 * (j + 1) + 1) = n * (2 * j + 1) + (n + n) by ring,
      frame_add, eq, two]
    apply Prod.ext <;> dsimp [prod] <;> ring

/-- An exact odd cofactor in F_(12 · 2^e · (2j+1)+2) - 1. -/
theorem odd_cofactor (e j : ℕ) :
    ∃ v : ℕ, Nat.fib (12 * 2 ^ e * (2 * j + 1) + 2) = 1 + 2 ^ (e + 3) * (2 * v + 1) := by
  let n := 12 * 2 ^ e * (2 * j + 1)
  obtain ⟨A, B, h⟩ := odd_multiple (dyadic_lift e) j
  change frame n = _ at h
  obtain ⟨first, second⟩ := fib_coordinates n
  change ∃ v : ℕ, Nat.fib (n + 2) = _
  refine ⟨A + 2 * B, ?_⟩
  rw [Nat.fib_add_two, ← first, ← second, h, pow_add]
  dsimp
  ring

theorem exact_valuation (e j : ℕ) :
    padicValNat 2 (Nat.fib (12 * 2 ^ e * (2 * j + 1) + 2) - 1) = e + 3 := by
  obtain ⟨v, hv⟩ := odd_cofactor e j
  rw [hv, Nat.add_sub_cancel_left]
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- Any positive offset with odd 2-adic valuation makes X²-offset irreducible over ℚ. -/
theorem nonsquare_of_odd_valuation {d : ℕ} (odd : Odd (padicValNat 2 d)) :
    ¬ ∃ t : ℕ, d = t ^ 2 := by
  rintro ⟨t, rfl⟩
  rw [padicValNat.pow] at odd
  obtain ⟨u, hu⟩ := odd
  omega

#print axioms exact_valuation
#print axioms nonsquare_of_odd_valuation
end SunA154258.FibonacciTwoAdic
