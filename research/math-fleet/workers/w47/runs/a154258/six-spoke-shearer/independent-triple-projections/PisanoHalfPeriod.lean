import Mathlib

namespace A154258.PisanoHalfPeriod

def pair (R : Type*) [CommRing R] : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 => ((pair R n).2, (pair R n).1 + (pair R n).2)

theorem add_pair (R : Type*) [CommRing R] (n h : ℕ) :
    (pair R (n + h)).1 =
      (pair R h).1 * (pair R n).2 + ((pair R h).2 - (pair R h).1) * (pair R n).1 ∧
    (pair R (n + h)).2 =
      (pair R h).2 * (pair R n).2 + (pair R h).1 * (pair R n).1 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    constructor <;> simp only [Nat.succ_add, pair, ha, hb] <;> ring

theorem cassini_pair (R : Type*) [CommRing R] (n : ℕ) :
    (pair R n).2 ^ 2 - (pair R n).2 * (pair R n).1 - (pair R n).1 ^ 2 =
      (-1 : R) ^ n := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pow_succ (-1 : R) n]
    simp only [pair]
    rw [← ih]
    ring

/-- Catalan's identity written with natural indices and values in any commutative ring. -/
theorem catalan_pair (R : Type*) [CommRing R] (n h : ℕ) :
    (pair R (n+h)).1 ^ 2 - (pair R n).1 * (pair R (n+(h+h))).1 =
      (pair R h).1 ^ 2 * (-1 : R)^n := by
  obtain ⟨ha, hb⟩ := add_pair R h h
  have hs := (add_pair R n h).1
  have hd := (add_pair R n (h+h)).1
  rw [ha, hb] at hd
  rw [hs, hd, ← cassini_pair R n]
  ring

theorem square_shift_of_return (R : Type*) [CommRing R] (n h : ℕ)
    (period : pair R (h+h) = (0, 1)) :
    (pair R (n+h)).1 ^ 2 - (pair R n).1 ^ 2 =
      (pair R h).1 ^ 2 * (-1 : R)^n := by
  have hd := (add_pair R n (h+h)).1
  rw [period] at hd
  simp at hd
  simpa only [hd, pow_two] using catalan_pair R n h

theorem half_period_square_shift (R : Type*) [CommRing R]
    (k n : ℕ) (period : pair R ((2*k+1)+(2*k+1)) = (0, 1)) :
    5 * ((pair R (n+(2*k+1))).1 ^ 2 - (pair R n).1 ^ 2) = 4 * (-1 : R) ^ n := by
  let h := 2*k+1
  let x := (pair R h).2
  let y := (pair R h).1
  have per : pair R (h+h) = (0, 1) := period
  obtain ⟨ha, hb⟩ := add_pair R h h
  rw [per] at ha hb
  change (0 : R) = y*x + (x-y)*y at ha
  change (1 : R) = x*x + y*y at hb
  have first : 2*x*y-y^2 = 0 := by linear_combination -ha
  have second : x^2+y^2 = 1 := by linear_combination -hb
  have norm : x^2-x*y-y^2 = -1 := by
    change (pair R h).2 ^ 2 - (pair R h).2 * (pair R h).1 - (pair R h).1 ^ 2 = -1
    rw [cassini_pair]
    dsimp [h]
    rw [pow_add, pow_mul]
    norm_num
  have hxy : 5*x*y = 2 := by linear_combination 2*first + second - norm
  have hy : 5*y^2 = 4 := by linear_combination -first + 2*second - 2*norm
  have hx : 5*x^2 = 1 := by linear_combination 5*second - hy
  let a := (pair R n).2
  let b := (pair R n).1
  have hs := (add_pair R n h).1
  change (pair R (n+h)).1 = y*a + (x-y)*b at hs
  change 5 * ((pair R (n+h)).1 ^ 2 - b^2) = 4 * (-1 : R) ^ n
  rw [hs]
  have hn : a^2-a*b-b^2 = (-1 : R)^n := cassini_pair R n
  linear_combination b^2*hx + (2*a*b-2*b^2)*hxy + (a-b)^2*hy + 4*hn

theorem pair_natFib (R : Type*) [CommRing R] (n : ℕ) :
    pair R n = ((Nat.fib n : R), (Nat.fib (n+1) : R)) := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    rw [pair, ih]
    change ((Nat.fib (n+1) : R), (Nat.fib n : R) + (Nat.fib (n+1) : R)) =
      ((Nat.fib (n+1) : R), (Nat.fib (n+2) : R))
    rw [Nat.fib_add_two, Nat.cast_add]

theorem natFib_half_period (R : Type*) [CommRing R] (k n : ℕ)
    (hz : (Nat.fib ((2*k+1)+(2*k+1)) : R) = 0)
    (ho : (Nat.fib (((2*k+1)+(2*k+1))+1) : R) = 1) :
    5 * ((Nat.fib (n+(2*k+1)) : R)^2 - (Nat.fib n : R)^2) = 4 * (-1 : R)^n := by
  have hp : pair R ((2*k+1)+(2*k+1)) = (0, 1) := by rw [pair_natFib, hz, ho]
  simpa only [pair_natFib] using half_period_square_shift R k n hp

end A154258.PisanoHalfPeriod
